#include "ffta.h"

/* Complete target [0x0800C804, 0x0800C9E4): 480 bytes.
 * The two-wave form of src/0800C720.c: every scanline gets the base value, and
 * the rows from first_row to last_row add one or two sine waves.  Amplitude and
 * step of a wave come from per-row tables where these are set. */

typedef struct {
    u8 phase;
    u8 amplitude;
    u8 frame_step;
    u8 row_step;
    const u8 *amplitudes;
    const u8 *row_steps;
} Wave;

typedef struct {
    s16 base;
    u8 first_row;
    u8 last_row;
    Wave first;
    Wave second;
} ScanlineEffect;

/* As in src/0800C720.c.  Every store reads the byte it replaces first and
 * drops the value (0x0800C874-0x0800C87C, 0x0800C964-0x0800C96C,
 * 0x0800C9BE-0x0800C9C4), which only a volatile member gives. */
typedef struct __attribute__((packed)) {
    volatile s16 value;
} ScanlineValue;

extern s32 func_08007A4C(u8 angle);

void func_0800C804(ScanlineEffect *effect, u16 *cursor, u8 stride)
{
    s16 base;
    u8 two_waves;
    s16 amplitude;
    u8 phase;
    u8 row;
    u8 phase2 = 0;
    s16 amplitude2 = 0;

    base = effect->base;
    two_waves = effect->second.amplitude != 0;
    effect->first.phase += effect->first.frame_step;
    amplitude = effect->first.amplitude;
    phase = effect->first.phase;
    if (two_waves) {
        effect->second.phase += effect->second.frame_step;
        amplitude2 = effect->second.amplitude;
        phase2 = effect->second.phase;
    }
    for (row = 0; row < effect->first_row; row++) {
        ((ScanlineValue *)cursor)->value = base;
        phase += effect->first.row_step;
        phase2 += effect->second.row_step;
        cursor = (u16 *)((u8 *)cursor + stride);
    }
    for (; row <= effect->last_row; row++) {
        s16 offset = 0;

        if (effect->first.amplitudes == 0) {
            if (amplitude)
                offset = ((s16)func_08007A4C(phase) * amplitude) >> 8;
        } else if (effect->first.amplitudes[row]) {
            offset = ((s16)func_08007A4C(phase) * effect->first.amplitudes[row]) >> 8;
        }
        if (two_waves) {
            s16 offset2 = 0;

            if (effect->second.amplitudes == 0) {
                if (amplitude2)
                    offset2 = ((s16)func_08007A4C(phase2) * amplitude2) >> 8;
            } else if (effect->second.amplitudes[row]) {
                offset2 = ((s16)func_08007A4C(phase2) * effect->second.amplitudes[row]) >> 8;
            }
            offset += offset2;
        }
        offset += base;
        ((ScanlineValue *)cursor)->value = offset;
        phase += effect->first.row_steps ? effect->first.row_steps[row] : effect->first.row_step;
        if (two_waves)
            phase2 += effect->second.row_steps ? effect->second.row_steps[row] : effect->second.row_step;
        cursor = (u16 *)((u8 *)cursor + stride);
    }
    for (; row < 160; row++) {
        ((ScanlineValue *)cursor)->value = base;
        cursor = (u16 *)((u8 *)cursor + stride);
    }
}
