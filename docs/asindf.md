# `mathri_asindf_*`, `mathri_acosdf_*`, `mathri_atandf_*`: binary32 arc sine, arc cosine and arc tangent in degrees

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_acosdf_p0` | [-1, 1] | 154 / 38.6<br>(154 / 38.7) | 236 / 238<br>(237 / 238) | 236 / 238<br>(237 / 239) | 237 / 238<br>(237 / 238) |
| | All (log-uniform) | 49.9 / 26.8<br>(50.1 / 26.8) | 150 / 154<br>(150 / 150) | 150 / 154<br>(150 / 150) | 150 / 152<br>(150 / 150) |
| `mathri_acosdf_p0_x4` | [-1, 1] | 263 / 50.7<br>(263 / 50.6) | 350 / 88.0<br>(350 / 88.1) | 350 / 88.2<br>(351 / 88.2) | 350 / 88.2<br>(350 / 88.2) |
| | All (log-uniform) | 149 / 25.3<br>(149 / 25.2) | 236 / 60.5<br>(236 / 60.5) | 236 / 60.4<br>(235 / 60.2) | 236 / 60.5<br>(236 / 60.6) |
| `mathri_acosdf_p0_x8` | [-1, 1] | 482 / 53.1<br>(481 / 52.9) | 582 / 71.1<br>(582 / 71.3) | 582 / 71.3<br>(581 / 71.3) | 582 / 71.3<br>(582 / 71.3) |
| | All (log-uniform) | 254 / 26.3<br>(255 / 26.3) | 355 / 43.0<br>(355 / 43.1) | 355 / 43.0<br>(355 / 43.1) | 356 / 43.3<br>(355 / 43.1) |
| `mathri_acosdf_p0_x16` | [-1, 1] | 953 / 57.4<br>(953 / 57.6) | 1062 / 65.1<br>(1063 / 65.3) | 1061 / 65.1<br>(1066 / 65.2) | 1062 / 65.3<br>(1064 / 65.4) |
| | All (log-uniform) | 488 / 29.1<br>(490 / 29.2) | 594 / 36.6<br>(595 / 36.5) | 593 / 36.6<br>(595 / 36.6) | 594 / 36.6<br>(596 / 36.5) |
| `mathri_asindf_p0` | [-1, 1] | 154 / 32.3<br>(154 / 32.4) | 231 / 234<br>(231 / 234) | 231 / 234<br>(231 / 234) | 231 / 234<br>(231 / 233) |
| | All (log-uniform) | 41.8 / 13.8<br>(41.9 / 13.8) | 119 / 121<br>(119 / 120) | 119 / 121<br>(119 / 120) | 119 / 121<br>(119 / 121) |
| `mathri_asindf_p0_x4` | [-1, 1] | 189 / 32.4<br>(189 / 32.3) | 279 / 70.2<br>(279 / 70.4) | 279 / 70.5<br>(279 / 70.3) | 279 / 70.4<br>(279 / 70.4) |
| | All (log-uniform) | 102 / 14.9<br>(102 / 15.0) | 185 / 47.0<br>(185 / 47.1) | 186 / 47.0<br>(185 / 47.1) | 185 / 47.0<br>(185 / 47.0) |
| `mathri_asindf_p0_x8` | [-1, 1] | 309 / 30.9<br>(309 / 30.9) | 407 / 49.5<br>(408 / 49.4) | 407 / 49.5<br>(407 / 49.5) | 408 / 49.5<br>(408 / 49.5) |
| | All (log-uniform) | 165 / 15.0<br>(164 / 15.0) | 260 / 31.2<br>(260 / 31.2) | 260 / 31.3<br>(260 / 31.2) | 260 / 31.2<br>(259 / 31.2) |
| `mathri_asindf_p0_x16` | [-1, 1] | 517 / 30.6<br>(516 / 30.2) | 622 / 38.2<br>(624 / 38.2) | 621 / 38.1<br>(624 / 38.2) | 623 / 38.2<br>(626 / 38.3) |
| | All (log-uniform) | 288 / 16.3<br>(288 / 16.3) | 399 / 24.2<br>(398 / 24.3) | 399 / 24.2<br>(399 / 24.3) | 398 / 24.2<br>(398 / 24.3) |
| `mathri_atandf_p0` | [-π/2, π/2] | 100 / 20.4<br>(99.6 / 20.6) | 172 / 174<br>(173 / 175) | 172 / 175<br>(173 / 175) | 172 / 174<br>(173 / 176) |
| | All (log-uniform) | 54.2 / 25.9<br>(54.1 / 26.0) | 131 / 134<br>(131 / 136) | 131 / 134<br>(131 / 134) | 131 / 134<br>(131 / 134) |
| `mathri_atandf_p0_x4` | [-π/2, π/2] | 131 / 19.3<br>(131 / 19.2) | 217 / 54.8<br>(216 / 54.6) | 217 / 54.8<br>(215 / 54.6) | 217 / 54.9<br>(215 / 54.7) |
| | All (log-uniform) | 110 / 16.1<br>(110 / 16.1) | 188 / 48.8<br>(188 / 48.6) | 189 / 48.6<br>(188 / 48.5) | 189 / 48.6<br>(188 / 48.6) |
| `mathri_atandf_p0_x8` | [-π/2, π/2] | 206 / 20.7<br>(205 / 20.6) | 298 / 35.6<br>(299 / 35.7) | 297 / 35.7<br>(298 / 35.6) | 298 / 35.6<br>(299 / 35.6) |
| | All (log-uniform) | 170 / 16.0<br>(170 / 16.0) | 261 / 31.6<br>(261 / 31.7) | 261 / 31.6<br>(261 / 31.7) | 261 / 31.6<br>(260 / 31.7) |
| `mathri_atandf_p0_x16` | [-π/2, π/2] | 343 / 20.4<br>(343 / 20.3) | 452 / 27.5<br>(450 / 27.6) | 451 / 27.6<br>(450 / 27.6) | 451 / 27.4<br>(450 / 27.6) |
| | All (log-uniform) | 286 / 16.9<br>(285 / 17.0) | 392 / 23.8<br>(393 / 23.9) | 393 / 23.9<br>(394 / 24.1) | 393 / 23.8<br>(393 / 23.9) |

## What is promised

`arcsin x`, `arccos x` and `arctan x` times `180/π`, faithful (`p0`: within 1 ulp), with no axiom. `asind` and `acosd` give NaN outside `[-1, 1]`. `asind(±0)` and `atand(±0)` are `±0`, and `atand(±∞)` is exactly `±90`. NaN gives NaN. The statements are `Mathri.Special.ArcDeg.AsinDSpec32`, `AcosDSpec32` and `AtanDSpec32` in [`Mathri/Special/ArcDeg/Spec.lean`](../Mathri/Special/ArcDeg/Spec.lean). At the other rational values (`asind(0.5)`, `atand(1)`) they promise 1 ulp; the tests find the exact value.

There is no `cr` and no `in` yet: they need a search of the hard cases, which has not been made.

## Programs

`RN32(g(x)·RN(180/π))` in binary64, where `g` is the faithful binary64 [`asin`, `acos` or `atan`](atan.md) without FMA, so one program serves both kinds of targets. The value before the last rounding is within `2^-48` relative of the exact one (`Mathri/Special/ArcDeg/F32/P0/Fn.lean`).

## Tests

[`tests/ext_arcdeg.c`](../tests/ext_arcdeg.c) compares every name and its SPMD versions with MPFR's `mpfr_asinu`, `mpfr_acosu` and `mpfr_atanu`, in the four rounding modes.
