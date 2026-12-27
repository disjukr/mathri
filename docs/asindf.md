# `mathri_asindf_*`, `mathri_acosdf_*`, `mathri_atandf_*`: binary32 arc sine, arc cosine and arc tangent in degrees

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_acosdf_p0` | [-1, 1] | 154 / 38.7<br>(154 / 38.6) | 240 / 239<br>(236 / 238) | 239 / 239<br>(236 / 238) | 240 / 239<br>(236 / 238) |
| | All (log-uniform) | 50.3 / 26.8<br>(50.1 / 26.8) | 151 / 152<br>(150 / 151) | 151 / 152<br>(150 / 151) | 151 / 152<br>(150 / 151) |
| `mathri_acosdf_p0_x4` | [-1, 1] | 263 / 50.7<br>(262 / 50.6) | 350 / 88.2<br>(350 / 88.3) | 350 / 88.3<br>(350 / 88.3) | 350 / 88.3<br>(350 / 88.2) |
| | All (log-uniform) | 149 / 25.3<br>(149 / 25.2) | 236 / 60.7<br>(236 / 60.5) | 237 / 60.7<br>(236 / 60.5) | 236 / 60.6<br>(236 / 60.5) |
| `mathri_acosdf_p0_x8` | [-1, 1] | 482 / 53.0<br>(481 / 53.0) | 581 / 71.2<br>(581 / 71.2) | 583 / 71.3<br>(582 / 71.3) | 583 / 71.3<br>(582 / 71.3) |
| | All (log-uniform) | 254 / 26.3<br>(254 / 26.4) | 355 / 42.9<br>(355 / 43.1) | 355 / 43.0<br>(354 / 43.1) | 354 / 43.0<br>(355 / 43.1) |
| `mathri_acosdf_p0_x16` | [-1, 1] | 953 / 57.7<br>(955 / 57.6) | 1063 / 65.4<br>(1060 / 65.2) | 1061 / 65.0<br>(1061 / 65.1) | 1062 / 65.2<br>(1059 / 65.2) |
| | All (log-uniform) | 488 / 29.2<br>(487 / 29.1) | 592 / 36.5<br>(592 / 36.5) | 594 / 36.5<br>(593 / 36.4) | 593 / 36.5<br>(593 / 36.5) |
| `mathri_asindf_p0` | [-1, 1] | 154 / 32.2<br>(154 / 32.4) | 232 / 234<br>(231 / 233) | 232 / 232<br>(231 / 233) | 232 / 233<br>(231 / 233) |
| | All (log-uniform) | 41.6 / 13.9<br>(41.8 / 13.8) | 119 / 119<br>(119 / 121) | 121 / 119<br>(119 / 120) | 121 / 119<br>(119 / 120) |
| `mathri_asindf_p0_x4` | [-1, 1] | 189 / 32.4<br>(189 / 32.4) | 279 / 70.2<br>(283 / 71.3) | 279 / 70.5<br>(283 / 71.3) | 281 / 70.5<br>(283 / 71.4) |
| | All (log-uniform) | 102 / 14.9<br>(102 / 14.9) | 185 / 47.1<br>(187 / 47.7) | 185 / 47.1<br>(187 / 47.8) | 185 / 47.1<br>(187 / 47.7) |
| `mathri_asindf_p0_x8` | [-1, 1] | 309 / 30.7<br>(309 / 30.8) | 408 / 49.5<br>(408 / 49.5) | 408 / 49.5<br>(407 / 49.5) | 407 / 49.5<br>(408 / 49.5) |
| | All (log-uniform) | 165 / 15.0<br>(164 / 14.9) | 260 / 31.2<br>(260 / 31.3) | 260 / 31.2<br>(260 / 31.3) | 260 / 31.3<br>(260 / 31.3) |
| `mathri_asindf_p0_x16` | [-1, 1] | 516 / 30.2<br>(517 / 30.4) | 626 / 38.0<br>(626 / 38.4) | 629 / 38.2<br>(625 / 38.4) | 625 / 38.0<br>(622 / 38.2) |
| | All (log-uniform) | 287 / 16.2<br>(288 / 16.3) | 398 / 24.3<br>(398 / 24.3) | 399 / 24.2<br>(398 / 24.2) | 399 / 24.3<br>(398 / 24.2) |
| `mathri_atandf_p0` | [-π/2, π/2] | 100 / 20.5<br>(99.7 / 21.2) | 172 / 175<br>(173 / 175) | 172 / 175<br>(173 / 175) | 172 / 175<br>(173 / 175) |
| | All (log-uniform) | 54.0 / 25.9<br>(53.9 / 25.8) | 131 / 135<br>(131 / 134) | 131 / 134<br>(131 / 134) | 131 / 134<br>(131 / 134) |
| `mathri_atandf_p0_x4` | [-π/2, π/2] | 131 / 19.2<br>(131 / 19.2) | 216 / 54.7<br>(215 / 54.8) | 216 / 54.7<br>(215 / 54.7) | 215 / 54.7<br>(215 / 54.6) |
| | All (log-uniform) | 111 / 16.2<br>(110 / 16.1) | 187 / 48.4<br>(188 / 48.6) | 188 / 48.4<br>(188 / 48.7) | 188 / 48.5<br>(188 / 48.5) |
| `mathri_atandf_p0_x8` | [-π/2, π/2] | 205 / 20.7<br>(205 / 20.6) | 305 / 36.6<br>(298 / 35.7) | 305 / 36.5<br>(298 / 35.7) | 305 / 36.7<br>(298 / 35.6) |
| | All (log-uniform) | 170 / 16.1<br>(170 / 16.1) | 261 / 31.6<br>(260 / 31.6) | 261 / 31.7<br>(261 / 31.6) | 261 / 31.8<br>(261 / 31.5) |
| `mathri_atandf_p0_x16` | [-π/2, π/2] | 341 / 20.1<br>(342 / 20.5) | 449 / 27.4<br>(448 / 27.4) | 450 / 27.5<br>(447 / 27.5) | 450 / 27.4<br>(446 / 27.3) |
| | All (log-uniform) | 286 / 16.8<br>(286 / 16.6) | 390 / 23.8<br>(392 / 23.9) | 390 / 23.9<br>(392 / 23.7) | 392 / 23.7<br>(392 / 23.7) |

## What is promised

`arcsin x`, `arccos x` and `arctan x` times `180/π`, faithful (`p0`: within 1 ulp), with no axiom. `asind` and `acosd` give NaN outside `[-1, 1]`. `asind(±0)` and `atand(±0)` are `±0`, and `atand(±∞)` is exactly `±90`. NaN gives NaN. The statements are `Mathri.Special.ArcDeg.AsinDSpec32`, `AcosDSpec32` and `AtanDSpec32` in [`Mathri/Special/ArcDeg/Spec.lean`](../Mathri/Special/ArcDeg/Spec.lean). At the other rational values (`asind(0.5)`, `atand(1)`) they promise 1 ulp; the tests find the exact value.

There is no `cr` and no `in` yet: they need a search of the hard cases, which has not been made.

## Programs

`RN32(g(x)·RN(180/π))` in binary64, where `g` is the faithful binary64 [`asin`, `acos` or `atan`](atan.md) without FMA, so one program serves both kinds of targets. The value before the last rounding is within `2^-48` relative of the exact one (`Mathri/Special/ArcDeg/F32/P0/Fn.lean`).

## Tests

[`tests/ext_arcdeg.c`](../tests/ext_arcdeg.c) compares every name and its SPMD versions with MPFR's `mpfr_asinu`, `mpfr_acosu` and `mpfr_atanu`, in the four rounding modes.
