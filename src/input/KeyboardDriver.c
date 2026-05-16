/*****

$Id: KeyboardDriver.c,v 1.1 1993/06/14 21:17:44 dplatt Exp $

$Log: KeyboardDriver.c,v $
 * Revision 1.1  1993/06/14  21:17:44  dplatt
 * Dragon beta
 *

*****/

/*
  Copyright The 3DO Company Inc., 1993
  All Rights Reserved Worldwide.
  Company confidential and proprietary.
  Contains unpublished technical data.
*/

/*
  KeyboardDriver.c - Control Port driverlet code for 3DO keyboards.

*/

#include "types.h"
#include "item.h"
#include "kernel.h"
#include "mem.h"
#include "nodes.h"
#include "debug.h"
#include "list.h"
#include "device.h"
#include "driver.h"
#include "kernel.h"
#include "kernelnodes.h"
#include "io.h"
#include "operror.h"

#include "event.h"
#include "hardware.h" 
#include "controlport.h"

#include "event.h"
#include "poddriver.h"

#ifdef ARMC
#include "stdio.h"
#else
#include <stdlib.h>
#endif

extern int32 debugFlag;

/* #define DEBUG */

#ifdef DEBUG
# define DBUG(x)  printf x
#else
# define DBUG(x) /* x */
#endif

#ifdef DEBUG2
# define DBUG2(x)  printf x
#else
# define DBUG2(x) /* x */
#endif

#define DBUG0(x) if (debugFlag) { printf x ; }

#include "strings.h"

/*
  3DO keyboard driverlet.

  Private data assignments:
    [0] KB_COMMANDOUT  -- command byte to be sent
    [1] KB_DATAOUT     -- data byte(s) to be sent or echoed
    [2] KB_PHASE       -- handshake / startup phase
    [3] KB_KEYMATRIX   -- pointer to 2 x 32-byte key matrices:
                         first 32 bytes = current, next 32 = previous
                         (256 bits each, one bit per scancode)
    [4] KB_LEDBITS     -- LED bits to be sent (NumLock / CapsLock /
                         ScrollLock per KEYBOARD_LED_* in event.h)
    [5] KB_SENDLEDS    -- nonzero if LED bits need to be sent out
    [6] KB_PARSESTATE  -- byte stream parser state (PS/2 prefixes,
                         see PARSE_* below)
    [7] KB_EVENTS_RDY  -- EVENTBIT0_Keyboard* bits accumulated for
                         next PD_AppendEventFrames pass

  The host commands and status codes below match the IBM PS/2
  keyboard protocol. 3DO never released a keyboard, but every
  symbol in the (otherwise-stub) original driverlet (0xED set-LEDs,
  0xF4 enable, 0xF5 disable, 0xFF reset, 0xAA init-OK, 0xF0 key-up
  prefix, 0xFE resend, 0xFD failure) lines up exactly with PS/2
  Scan Code Set 2 -- which is what we implement here.

  Wire format on PBUS per portfolio_os/src/input/EventBroker.c
  BitTable[24]: 24 bits in / 16 bits out per field. We treat the
  byte 0 of the input (after the device-ID strip) as the next
  scancode byte, exactly as a PS/2 keyboard would deliver it.
  base[0] is the device-class byte (0x02 or 0x4B); base[1] is the
  freshest scancode byte; we only consume new bytes when they
  differ from the previous frame's value (0x00 = no key in
  flight).
*/

#define KB_COMMANDOUT  0
#define KB_DATAOUT     1
#define KB_PHASE       2
#define KB_KEYMATRIX   3
#define KB_LEDBITS     4
#define KB_SENDLEDS    5
#define KB_PARSESTATE  6
#define KB_EVENTS_RDY  7
/* Byte 1 of the keyboard's PBUS frame is the current scancode byte.
   When no scancode is in flight, the keyboard transmits 0x00. */
#define KB_LASTBYTE_OFFSET   1

/* Parser state -- the lower nibble holds flag bits. */
#define PARSE_RELEASE   0x01u   /* next byte is a release scancode */
#define PARSE_EXTENDED  0x02u   /* next byte is an E0-prefixed key */
/* Upper byte caches the last consumed scancode-byte so we ignore
   stale repeats (the keyboard transmits the same byte until a new
   one is available). */
#define PARSE_LASTBYTE_MASK  0xFF00u
#define PARSE_LASTBYTE_SHIFT 8

#define KBCMD_HANDSHAKE 0x00
#define KBCMD_STATUS    0xED
#define KBCMD_ENABLE    0xF4
#define KBCMD_DISABLE   0xF5
#define KBCMD_RESENT    0xF6
#define KBCMD_RESET     0xFF

#define KBSTAT_OVERRUN  0x00
#define KBSTAT_INITOK   0xAA
#define KBSTAT_KEYUP    0xF0
#define KBSTAT_FAILURE  0xFD
#define KBSTAT_RESEND   0xFE

#define KBSCAN_EXTPREFIX 0xE0  /* PS/2 extended-key prefix */

static void StampFrame(EventFrame *thisFrame, Pod *thisPod) {
  thisFrame->ef_PodNumber = thisPod->pod_Number;
  thisFrame->ef_PodPosition = thisPod->pod_Position;
  thisFrame->ef_GenericPosition =
    thisPod->pod_GenericNumber[GENERIC_Keyboard];
  DBUG0(("Stamped event pod %d position %d generic %d\n",thisFrame->ef_PodNumber, thisFrame->ef_PodPosition, thisFrame->ef_GenericPosition));
}

Err KeyboardDriver(PodInterface *interfaceStruct)
{
  Pod *pod;
  uint32 events, dataOut;
  uint8 *base;
  EventFrame *thisFrame;
  uint32 *matrix;          /* points at the current 32-byte matrix */
  uint32 parseState;
  uint8 inByte, lastByte, scanCode;
  KeyboardEventData *ked;

  pod = interfaceStruct->pi_Pod;
  DBUG(("Keyboard driver, function %d\n", interfaceStruct->pi_Command));

  switch (interfaceStruct->pi_Command) {
  case PD_InitDriver:
    DBUG0(("Keyboard driverlet init\n"));
    break;

  case PD_InitPod:
    DBUG0(("Keyboard pod init\n"));
    memset(pod->pod_PrivateData, 0, sizeof pod->pod_PrivateData);
    /* Allocate 64 bytes: first 32 = current key matrix, next 32 =
       previous-frame snapshot. We compare them at PD_AppendEventFrames
       time to spot per-key transitions. */
    pod->pod_PrivateData[KB_KEYMATRIX] = (uint32) malloc(64);
    if (!pod->pod_PrivateData[KB_KEYMATRIX]) {
      return MakeKErr(ER_SEVER,ER_C_STND,ER_NoMem);
    }
    memset((void *) pod->pod_PrivateData[KB_KEYMATRIX], 0, 64);
    pod->pod_PrivateData[KB_SENDLEDS] = TRUE;
    pod->pod_PrivateData[KB_PARSESTATE] = 0;
    pod->pod_PrivateData[KB_EVENTS_RDY] = 0;
    pod->pod_Flags = POD_IsKeyboard;
    break;

  case PD_ParsePodInput:
    DBUG(("Keyboard parse data\n"));
    base = interfaceStruct->pi_ControlPortBuffers->
        mb_Segment[MB_INPUT_SEGMENT].bs_SegmentBase + pod->pod_InputByteOffset;

    matrix     = (uint32 *) pod->pod_PrivateData[KB_KEYMATRIX];
    parseState = pod->pod_PrivateData[KB_PARSESTATE];
    lastByte   = (uint8)((parseState & PARSE_LASTBYTE_MASK) >> PARSE_LASTBYTE_SHIFT);
    inByte     = base[KB_LASTBYTE_OFFSET];

    events = EVENTBIT0_KeyboardDataArrived;  /* heartbeat, every frame */

    /* Only act on a NEW byte. The keyboard repeats its most-recent
       byte until a new event arrives. */
    if (inByte != 0 && inByte != lastByte) {
      switch (inByte) {
      case KBSTAT_INITOK:
        /* Handshake reply. Clear matrix, reset parser. */
        memset(matrix, 0, 32);
        parseState &= ~(PARSE_RELEASE | PARSE_EXTENDED);
        events |= EVENTBIT0_KeyboardUpdate;
        break;
      case KBSCAN_EXTPREFIX:
        parseState |= PARSE_EXTENDED;
        break;
      case KBSTAT_KEYUP:
        parseState |= PARSE_RELEASE;
        break;
      case KBSTAT_FAILURE:
      case KBSTAT_RESEND:
      case KBSTAT_OVERRUN:
        /* Error byte -- drop in-progress key state. */
        parseState &= ~(PARSE_RELEASE | PARSE_EXTENDED);
        break;
      default:
        /* Regular scancode. Set/clear the corresponding bit. */
        scanCode = inByte;
        if (parseState & PARSE_EXTENDED) {
          /* PS/2 Set 2 extended keys: pack the E0-namespace into the
             upper half of the 256-bit matrix so left-Ctrl (0x14) and
             right-Ctrl (0xE0 0x14) don't collide. */
          scanCode |= 0x80;
        }
        {
          int idx = scanCode >> 5;        /* which uint32 in the matrix */
          uint32 mask = 1u << (scanCode & 0x1F);
          if (parseState & PARSE_RELEASE) {
            matrix[idx] &= ~mask;
            events |= EVENTBIT0_KeyboardKeyReleased
                    | EVENTBIT0_KeyboardUpdate;
          } else {
            /* Suppress repeat-press events for a key that's already
               down. PS/2 typeamatic keeps sending the same scancode;
               the host derives auto-repeat from time, not the wire. */
            if (!(matrix[idx] & mask)) {
              events |= EVENTBIT0_KeyboardKeyPressed
                      | EVENTBIT0_KeyboardUpdate;
            }
            matrix[idx] |= mask;
          }
        }
        parseState &= ~(PARSE_RELEASE | PARSE_EXTENDED);
        break;
      }
    }

    parseState = (parseState & ~PARSE_LASTBYTE_MASK)
               | (((uint32)inByte) << PARSE_LASTBYTE_SHIFT);
    pod->pod_PrivateData[KB_PARSESTATE] = parseState;

    pod->pod_EventsReady[0] = events;
    pod->pod_PrivateData[KB_EVENTS_RDY] = events;
    break;

  case PD_AppendEventFrames:
    events = (interfaceStruct->pi_TriggerMask[0]
              | interfaceStruct->pi_CaptureMask[0])
             & pod->pod_EventsReady[0];
    if (events == 0 && !interfaceStruct->pi_RecoverFromLostEvents) {
      break;
    }

    matrix = (uint32 *) pod->pod_PrivateData[KB_KEYMATRIX];

    if (events & EVENTBIT0_KeyboardKeyPressed) {
      thisFrame = (*interfaceStruct->pi_InitFrame)
                    (EVENTNUM_KeyboardKeyPressed,
                     sizeof (KeyboardEventData),
                     &interfaceStruct->pi_NextFrame,
                     &interfaceStruct->pi_EndOfFrameArea);
      if (thisFrame) {
        StampFrame(thisFrame, pod);
        ked = (KeyboardEventData *)&thisFrame->ef_EventData[0];
        memcpy(ked->ked_KeyMatrix, matrix, sizeof ked->ked_KeyMatrix);
      }
    }

    if (events & EVENTBIT0_KeyboardKeyReleased) {
      thisFrame = (*interfaceStruct->pi_InitFrame)
                    (EVENTNUM_KeyboardKeyReleased,
                     sizeof (KeyboardEventData),
                     &interfaceStruct->pi_NextFrame,
                     &interfaceStruct->pi_EndOfFrameArea);
      if (thisFrame) {
        StampFrame(thisFrame, pod);
        ked = (KeyboardEventData *)&thisFrame->ef_EventData[0];
        memcpy(ked->ked_KeyMatrix, matrix, sizeof ked->ked_KeyMatrix);
      }
    }

    if (interfaceStruct->pi_RecoverFromLostEvents
        || (events & EVENTBIT0_KeyboardUpdate)) {
      thisFrame = (*interfaceStruct->pi_InitFrame)
                    (EVENTNUM_KeyboardUpdate,
                     sizeof (KeyboardEventData),
                     &interfaceStruct->pi_NextFrame,
                     &interfaceStruct->pi_EndOfFrameArea);
      if (thisFrame) {
        StampFrame(thisFrame, pod);
        ked = (KeyboardEventData *)&thisFrame->ef_EventData[0];
        memcpy(ked->ked_KeyMatrix, matrix, sizeof ked->ked_KeyMatrix);
      }
    }

    if (events & EVENTBIT0_KeyboardDataArrived) {
      thisFrame = (*interfaceStruct->pi_InitFrame)
                    (EVENTNUM_KeyboardDataArrived,
                     sizeof (KeyboardEventData),
                     &interfaceStruct->pi_NextFrame,
                     &interfaceStruct->pi_EndOfFrameArea);
      if (thisFrame) {
        StampFrame(thisFrame, pod);
        ked = (KeyboardEventData *)&thisFrame->ef_EventData[0];
        memcpy(ked->ked_KeyMatrix, matrix, sizeof ked->ked_KeyMatrix);
      }
    }

    break;
  case PD_ProcessCommand:
    interfaceStruct->pi_CommandOutLen = 0;
    if (interfaceStruct->pi_CommandIn[0] != GENERIC_Keyboard ||
	interfaceStruct->pi_CommandIn[1] != GENERIC_KEYBOARD_SetLEDs) {
      return MAKEEB(ER_SEVERE,ER_C_STND,ER_NotSupported);
    }
    /* Caller passes 3 bytes:
         [0] GENERIC_Keyboard, [1] GENERIC_KEYBOARD_SetLEDs,
         [2] LED bitmask (KEYBOARD_LED_NUMLOCK / CAPSLOCK / SCROLLLOCK).
       Queue the standard PS/2 0xED set-LEDs command followed by the
       requested state. Output frame goes out next PD_ConstructPodOutput
       cycle. */
    pod->pod_PrivateData[KB_COMMANDOUT] = KBCMD_STATUS;
    pod->pod_PrivateData[KB_DATAOUT]    = interfaceStruct->pi_CommandIn[2]
                                         & (KEYBOARD_LED_SCROLLLOCK
                                          | KEYBOARD_LED_NUMLOCK
                                          | KEYBOARD_LED_CAPSLOCK);
    pod->pod_PrivateData[KB_LEDBITS]    = pod->pod_PrivateData[KB_DATAOUT];
    pod->pod_PrivateData[KB_SENDLEDS]   = TRUE;
    pod->pod_Blipvert = TRUE; /* output bits changed, must send */
    break;
  case PD_ConstructPodOutput:
    DBUG(("Build output for a keyboard\n"));
    dataOut = (pod->pod_PrivateData[KB_COMMANDOUT] << 24) |
      pod->pod_PrivateData[KB_DATAOUT];
    (*interfaceStruct->pi_PackBits)(dataOut,
				    24,
				    FALSE,
				    interfaceStruct->pi_ControlPortBuffers,
				    MB_OUTPUT_SEGMENT);
    break;
  default:
    break;
  }
  return 0;
}
