# `mathri_asindf_*`, `mathri_acosdf_*`, `mathri_atandf_*`: binary32 arc sine, arc cosine and arc tangent in degrees

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_acosdf_p0` | [-1, 1] | 154 / 38.1<br>(154 / 38.2) | 237 / 238<br>(237 / 238) | 236 / 238<br>(236 / 238) | 237 / 238<br>(237 / 238) |
| | All (log-uniform) | 50.3 / 26.7<br>(50.5 / 26.8) | 152 / 152<br>(152 / 152) | 152 / 152<br>(152 / 152) | 152 / 152<br>(152 / 152) |
| `mathri_acosdf_p0_x4` | [-1, 1] | 261 / 49.2<br>(261 / 49.3) | 346 / 87.1<br>(346 / 87.0) | 346 / 87.2<br>(346 / 87.1) | 346 / 87.1<br>(346 / 87.0) |
| | All (log-uniform) | 148 / 24.8<br>(148 / 24.8) | 234 / 60.6<br>(234 / 60.4) | 234 / 60.5<br>(234 / 60.4) | 235 / 60.6<br>(234 / 60.4) |
| `mathri_acosdf_p0_x8` | [-1, 1] | 482 / 52.4<br>(480 / 52.5) | 577 / 70.5<br>(580 / 71.0) | 576 / 70.7<br>(579 / 71.0) | 577 / 70.5<br>(579 / 71.0) |
| | All (log-uniform) | 254 / 26.1<br>(254 / 26.0) | 351 / 42.7<br>(350 / 42.5) | 350 / 42.7<br>(350 / 42.5) | 350 / 42.6<br>(350 / 42.6) |
| `mathri_acosdf_p0_x16` | [-1, 1] | 922 / 56.1<br>(922 / 56.5) | 1044 / 64.6<br>(1040 / 64.9) | 1044 / 64.5<br>(1041 / 65.0) | 1043 / 64.6<br>(1042 / 65.0) |
| | All (log-uniform) | 479 / 27.4<br>(477 / 27.8) | 584 / 35.9<br>(582 / 36.0) | 583 / 35.9<br>(585 / 36.2) | 583 / 35.9<br>(582 / 36.2) |
| `mathri_asindf_p0` | [-1, 1] | 154 / 32.1<br>(154 / 32.1) | 231 / 233<br>(231 / 234) | 231 / 233<br>(231 / 234) | 231 / 233<br>(231 / 234) |
| | All (log-uniform) | 42.0 / 13.6<br>(42.0 / 13.6) | 121 / 121<br>(121 / 122) | 122 / 121<br>(122 / 121) | 122 / 121<br>(121 / 121) |
| `mathri_asindf_p0_x4` | [-1, 1] | 189 / 31.3<br>(189 / 31.4) | 276 / 70.0<br>(276 / 70.1) | 276 / 70.0<br>(276 / 70.1) | 276 / 70.0<br>(276 / 70.1) |
| | All (log-uniform) | 102 / 14.5<br>(102 / 14.6) | 186 / 47.6<br>(185 / 47.7) | 185 / 47.7<br>(186 / 47.7) | 186 / 47.6<br>(186 / 47.7) |
| `mathri_asindf_p0_x8` | [-1, 1] | 304 / 30.1<br>(304 / 30.2) | 402 / 48.9<br>(402 / 49.0) | 401 / 48.8<br>(402 / 48.9) | 402 / 48.9<br>(402 / 48.9) |
| | All (log-uniform) | 164 / 14.6<br>(164 / 14.6) | 264 / 31.9<br>(264 / 31.9) | 264 / 32.0<br>(264 / 32.0) | 264 / 32.0<br>(264 / 32.1) |
| `mathri_asindf_p0_x16` | [-1, 1] | 501 / 29.4<br>(499 / 29.3) | 602 / 37.1<br>(603 / 37.3) | 601 / 37.2<br>(603 / 37.3) | 600 / 37.3<br>(602 / 37.3) |
| | All (log-uniform) | 293 / 15.8<br>(293 / 16.1) | 404 / 24.9<br>(406 / 24.9) | 403 / 24.8<br>(406 / 25.0) | 404 / 24.9<br>(406 / 25.0) |
| `mathri_atandf_p0` | [-π/2, π/2] | 100 / 20.6<br>(100 / 20.2) | 174 / 176<br>(173 / 175) | 174 / 177<br>(173 / 175) | 174 / 176<br>(172 / 175) |
| | All (log-uniform) | 53.9 / 25.7<br>(53.9 / 25.6) | 132 / 135<br>(132 / 135) | 132 / 135<br>(132 / 135) | 132 / 135<br>(132 / 135) |
| `mathri_atandf_p0_x4` | [-π/2, π/2] | 130 / 18.4<br>(135 / 19.2) | 216 / 54.7<br>(217 / 55.2) | 216 / 54.7<br>(216 / 55.1) | 214 / 54.7<br>(216 / 55.1) |
| | All (log-uniform) | 109 / 15.9<br>(110 / 16.0) | 192 / 49.5<br>(194 / 50.3) | 192 / 49.3<br>(195 / 50.2) | 189 / 49.0<br>(194 / 50.3) |
| `mathri_atandf_p0_x8` | [-π/2, π/2] | 205 / 18.6<br>(203 / 18.6) | 297 / 35.6<br>(295 / 35.5) | 296 / 35.5<br>(295 / 35.4) | 298 / 35.5<br>(295 / 35.4) |
| | All (log-uniform) | 179 / 15.2<br>(180 / 15.3) | 272 / 32.9<br>(272 / 34.0) | 272 / 32.9<br>(272 / 34.0) | 272 / 32.9<br>(272 / 34.0) |
| `mathri_atandf_p0_x16` | [-π/2, π/2] | 326 / 18.6<br>(326 / 18.5) | 430 / 26.6<br>(430 / 26.6) | 430 / 26.6<br>(431 / 26.6) | 430 / 26.6<br>(430 / 26.5) |
| | All (log-uniform) | 277 / 15.6<br>(277 / 15.7) | 387 / 23.7<br>(387 / 23.8) | 388 / 23.8<br>(388 / 23.7) | 387 / 23.8<br>(385 / 23.7) |

## What is promised

`arcsin x`, `arccos x` and `arctan x` times `180/π`, faithful (`p0`: within 1 ulp), with no axiom. `asind` and `acosd` give NaN outside `[-1, 1]`. `asind(±0)` and `atand(±0)` are `±0`, and `atand(±∞)` is exactly `±90`. NaN gives NaN. The statements are `Mathri.Special.ArcDeg.AsinDSpec32`, `AcosDSpec32` and `AtanDSpec32` in [`Mathri/Special/ArcDeg/Spec.lean`](../Mathri/Special/ArcDeg/Spec.lean). At the other rational values (`asind(0.5)`, `atand(1)`) they promise 1 ulp; the tests find the exact value.

There is no `cr` and no `in` yet: they need a search of the hard cases, which has not been made.

## Programs

`RN32(g(x)·RN(180/π))` in binary64, where `g` is the faithful binary64 [`asin`, `acos` or `atan`](atan.md) without FMA, so one program serves both kinds of targets. The value before the last rounding is within `2^-48` relative of the exact one (`Mathri/Special/ArcDeg/F32/P0/Fn.lean`).

## Tests

[`tests/ext_arcdeg.c`](../tests/ext_arcdeg.c) compares every name and its SPMD versions with MPFR's `mpfr_asinu`, `mpfr_acosu` and `mpfr_atanu`, in the four rounding modes.
