# `mathri_sindf_*`, `mathri_cosdf_*`, `mathri_tandf_*`: binary32 sine, cosine and tangent of degrees

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Cephes `cosdgf` | [-90, 90] | 93.0 / 12.5 | 92.9 / 12.3 | 92.8 / 12.3 | 92.9 / 12.3 |
| | All (log-uniform) | 65.7 / 21.0 | 65.9 / 21.1 | 66.6 / 21.0 | 67.2 / 21.1 |
| `mathri_cosdf_cr` | [-90, 90] | 88.5 / 10.7<br>(88.5 / 10.7) | 205 / 206<br>(204 / 206) | 206 / 207<br>(206 / 206) | 206 / 207<br>(206 / 206) |
| | All (log-uniform) | 88.5 / 10.7<br>(88.5 / 10.7) | 173 / 173<br>(172 / 172) | 174 / 174<br>(173 / 173) | 178 / 179<br>(177 / 178) |
| `mathri_cosdf_cr_x4` | [-90, 90] | 96.4 / 8.6<br>(96.5 / 8.6) | 215 / 54.9<br>(212 / 54.1) | 216 / 55.6<br>(211 / 54.2) | 216 / 54.7<br>(213 / 53.3) |
| | All (log-uniform) | 96.5 / 8.6<br>(96.5 / 8.6) | 214 / 55.4<br>(214 / 55.2) | 214 / 55.3<br>(214 / 55.4) | 216 / 55.4<br>(215 / 55.4) |
| `mathri_cosdf_cr_x8` | [-90, 90] | 125 / 7.8<br>(125 / 7.8) | 260 / 32.0<br>(258 / 31.6) | 262 / 32.2<br>(259 / 32.0) | 270 / 33.2<br>(269 / 33.0) |
| | All (log-uniform) | 125 / 7.8<br>(125 / 7.8) | 277 / 33.7<br>(276 / 33.6) | 278 / 33.9<br>(277 / 33.9) | 287 / 35.2<br>(287 / 35.1) |
| `mathri_cosdf_cr_x16` | [-90, 90] | 149 / 6.8<br>(148 / 6.8) | 330 / 20.1<br>(333 / 20.2) | 329 / 20.1<br>(334 / 20.2) | 342 / 20.5<br>(346 / 20.7) |
| | All (log-uniform) | 150 / 6.9<br>(148 / 6.8) | 368 / 22.6<br>(371 / 22.8) | 371 / 22.8<br>(373 / 22.7) | 383 / 23.4<br>(385 / 23.4) |
| `mathri_cosdf_p0` | [-90, 90] | 87.9 / 10.1<br>(88.0 / 10.1) | 173 / 174<br>(173 / 174) | 173 / 174<br>(173 / 174) | 173 / 174<br>(173 / 173) |
| | All (log-uniform) | 87.9 / 10.1<br>(88.0 / 10.1) | 173 / 174<br>(173 / 173) | 173 / 174<br>(173 / 174) | 173 / 174<br>(173 / 174) |
| `mathri_cosdf_p0_x4` | [-90, 90] | 93.4 / 7.3<br>(93.5 / 7.3) | 174 / 44.5<br>(174 / 44.8) | 174 / 44.6<br>(174 / 44.8) | 174 / 44.8<br>(174 / 44.8) |
| | All (log-uniform) | 93.6 / 7.3<br>(93.6 / 7.3) | 174 / 44.8<br>(174 / 44.7) | 174 / 44.6<br>(174 / 44.8) | 174 / 44.5<br>(174 / 44.8) |
| `mathri_cosdf_p0_x8` | [-90, 90] | 121 / 6.6<br>(121 / 6.6) | 213 / 25.8<br>(213 / 25.7) | 213 / 25.9<br>(213 / 25.8) | 213 / 25.7<br>(213 / 25.8) |
| | All (log-uniform) | 121 / 6.6<br>(121 / 6.6) | 213 / 25.7<br>(213 / 25.7) | 213 / 25.8<br>(213 / 25.6) | 213 / 25.7<br>(213 / 25.6) |
| `mathri_cosdf_p0_x16` | [-90, 90] | 137 / 6.0<br>(137 / 6.0) | 244 / 14.7<br>(244 / 14.6) | 244 / 14.7<br>(244 / 14.6) | 244 / 14.7<br>(244 / 14.6) |
| | All (log-uniform) | 137 / 6.0<br>(137 / 6.0) | 244 / 14.7<br>(243 / 14.6) | 244 / 14.7<br>(243 / 14.6) | 244 / 14.7<br>(244 / 14.6) |
| Cephes `sindgf` | [-90, 90] | 89.3 / 28.8 | 89.5 / 28.7 | 89.4 / 28.8 | 89.5 / 28.8 |
| | All (log-uniform) | 63.2 / 21.0 | 63.4 / 21.0 | 63.1 / 20.8 | 63.8 / 21.0 |
| `mathri_sindf_cr` | [-90, 90] | 90.3 / 11.0<br>(90.3 / 11.0) | 209 / 210<br>(213 / 216) | 211 / 211<br>(217 / 217) | 219 / 219<br>(223 / 223) |
| | All (log-uniform) | 90.3 / 11.0<br>(90.3 / 11.0) | 212 / 212<br>(215 / 215) | 212 / 213<br>(218 / 219) | 221 / 222<br>(225 / 225) |
| `mathri_sindf_cr_x4` | [-90, 90] | 96.8 / 8.6<br>(96.9 / 8.6) | 212 / 55.0<br>(212 / 55.0) | 212 / 55.0<br>(212 / 55.0) | 213 / 54.6<br>(213 / 54.9) |
| | All (log-uniform) | 96.9 / 8.6<br>(97.0 / 8.6) | 214 / 55.5<br>(214 / 55.5) | 214 / 55.5<br>(214 / 55.5) | 215 / 55.1<br>(215 / 55.4) |
| `mathri_sindf_cr_x8` | [-90, 90] | 126 / 7.9<br>(126 / 7.8) | 265 / 33.0<br>(266 / 33.1) | 267 / 33.2<br>(268 / 33.2) | 277 / 34.4<br>(278 / 34.5) |
| | All (log-uniform) | 126 / 7.8<br>(126 / 7.9) | 272 / 33.6<br>(272 / 33.6) | 274 / 33.9<br>(274 / 33.9) | 284 / 35.1<br>(284 / 34.9) |
| `mathri_sindf_cr_x16` | [-90, 90] | 150 / 7.0<br>(151 / 7.0) | 341 / 20.9<br>(340 / 20.8) | 344 / 21.0<br>(344 / 20.9) | 357 / 21.5<br>(357 / 21.6) |
| | All (log-uniform) | 151 / 6.9<br>(150 / 7.0) | 357 / 21.8<br>(357 / 21.8) | 359 / 22.0<br>(360 / 22.0) | 374 / 22.4<br>(373 / 22.6) |
| `mathri_sindf_p0` | [-90, 90] | 90.3 / 10.6<br>(90.2 / 10.6) | 174 / 176<br>(174 / 175) | 174 / 176<br>(174 / 175) | 174 / 175<br>(174 / 175) |
| | All (log-uniform) | 90.3 / 10.6<br>(90.3 / 10.6) | 174 / 176<br>(174 / 175) | 174 / 176<br>(174 / 176) | 174 / 176<br>(174 / 176) |
| `mathri_sindf_p0_x4` | [-90, 90] | 94.3 / 7.6<br>(94.3 / 7.5) | 175 / 44.6<br>(175 / 44.6) | 175 / 44.6<br>(175 / 44.6) | 175 / 44.6<br>(174 / 44.6) |
| | All (log-uniform) | 94.4 / 7.5<br>(94.4 / 7.5) | 175 / 44.6<br>(175 / 44.6) | 175 / 44.6<br>(175 / 44.6) | 175 / 44.6<br>(175 / 44.6) |
| `mathri_sindf_p0_x8` | [-90, 90] | 122 / 6.6<br>(122 / 6.6) | 211 / 25.5<br>(211 / 25.4) | 211 / 25.6<br>(210 / 25.6) | 210 / 25.6<br>(211 / 25.6) |
| | All (log-uniform) | 122 / 6.7<br>(122 / 6.6) | 211 / 25.7<br>(211 / 25.7) | 211 / 25.6<br>(211 / 25.7) | 211 / 25.6<br>(211 / 25.7) |
| `mathri_sindf_p0_x16` | [-90, 90] | 139 / 6.1<br>(137 / 6.0) | 243 / 14.5<br>(240 / 14.3) | 242 / 14.6<br>(240 / 14.3) | 243 / 14.5<br>(240 / 14.4) |
| | All (log-uniform) | 139 / 6.1<br>(137 / 6.0) | 243 / 14.6<br>(241 / 14.4) | 243 / 14.6<br>(240 / 14.4) | 243 / 14.6<br>(241 / 14.4) |
| Cephes `tandgf` | [-90, 90] | 92.0 / 27.1 | 92.0 / 27.1 | 92.0 / 27.1 | 92.0 / 27.1 |
| | All (log-uniform) | 52.6 / 23.8 | 52.9 / 23.9 | 52.9 / 23.8 | 52.7 / 23.8 |
| `mathri_tandf_cr` | [-90, 90] | 101 / 14.1<br>(101 / 14.1) | 220 / 221<br>(220 / 222) | 222 / 222<br>(221 / 222) | 230 / 232<br>(230 / 232) |
| | All (log-uniform) | 101 / 14.1<br>(101 / 14.1) | 221 / 222<br>(221 / 223) | 222 / 223<br>(222 / 223) | 231 / 232<br>(231 / 232) |
| `mathri_tandf_cr_x4` | [-90, 90] | 113 / 11.5<br>(114 / 11.5) | 228 / 58.5<br>(228 / 58.3) | 227 / 58.4<br>(228 / 58.4) | 229 / 58.2<br>(228 / 58.2) |
| | All (log-uniform) | 114 / 11.5<br>(114 / 11.5) | 231 / 59.1<br>(231 / 59.2) | 231 / 59.1<br>(231 / 59.2) | 232 / 59.1<br>(232 / 59.0) |
| `mathri_tandf_cr_x8` | [-90, 90] | 152 / 10.1<br>(153 / 10.1) | 286 / 34.9<br>(285 / 34.8) | 287 / 34.9<br>(287 / 34.9) | 297 / 35.7<br>(295 / 35.6) |
| | All (log-uniform) | 152 / 10.2<br>(153 / 10.1) | 294 / 35.8<br>(293 / 35.7) | 295 / 35.8<br>(294 / 35.7) | 305 / 36.7<br>(304 / 36.6) |
| `mathri_tandf_cr_x16` | [-90, 90] | 187 / 9.2<br>(187 / 9.3) | 368 / 22.4<br>(369 / 22.5) | 369 / 22.4<br>(370 / 22.5) | 378 / 22.9<br>(380 / 22.9) |
| | All (log-uniform) | 187 / 9.2<br>(188 / 9.3) | 388 / 23.7<br>(390 / 23.8) | 390 / 23.7<br>(390 / 23.8) | 399 / 24.1<br>(400 / 24.2) |
| `mathri_tandf_p0` | [-90, 90] | 101 / 13.9<br>(101 / 13.9) | 182 / 184<br>(182 / 184) | 182 / 184<br>(182 / 184) | 182 / 184<br>(182 / 184) |
| | All (log-uniform) | 101 / 13.9<br>(101 / 13.9) | 182 / 184<br>(182 / 184) | 182 / 184<br>(182 / 184) | 182 / 181<br>(182 / 184) |
| `mathri_tandf_p0_x4` | [-90, 90] | 110 / 9.9<br>(110 / 9.9) | 191 / 49.6<br>(191 / 49.9) | 192 / 49.6<br>(192 / 49.7) | 192 / 49.7<br>(192 / 49.7) |
| | All (log-uniform) | 110 / 9.9<br>(110 / 9.9) | 193 / 49.7<br>(193 / 49.8) | 193 / 49.7<br>(193 / 49.7) | 193 / 49.6<br>(193 / 49.7) |
| `mathri_tandf_p0_x8` | [-90, 90] | 144 / 9.2<br>(144 / 9.2) | 234 / 28.9<br>(234 / 28.8) | 234 / 28.8<br>(234 / 28.7) | 234 / 28.9<br>(234 / 28.7) |
| | All (log-uniform) | 145 / 9.3<br>(145 / 9.3) | 235 / 29.0<br>(235 / 28.9) | 235 / 29.0<br>(235 / 28.9) | 235 / 28.9<br>(235 / 29.0) |
| `mathri_tandf_p0_x16` | [-90, 90] | 184 / 8.6<br>(184 / 8.6) | 280 / 17.2<br>(280 / 17.1) | 280 / 17.2<br>(280 / 17.2) | 280 / 17.2<br>(281 / 17.2) |
| | All (log-uniform) | 184 / 8.6<br>(184 / 8.6) | 281 / 17.2<br>(281 / 17.2) | 281 / 17.2<br>(281 / 17.2) | 281 / 17.2<br>(281 / 17.2) |

## What is promised

`sind(x) = sin(πx/180)`, `cosd(x) = cos(πx/180)` and `tand(x) = tan(πx/180)`, for every finite `x`: the reduction modulo 360 is exact at every exponent. Off the zeros and poles, `p0` is faithful, `cr` is correctly rounded in every rounding mode, and `in` is the strict enclosure. So `cr` gives the exact value where it is rational: `sind(30) = 0.5`, `cosd(120) = -0.5`, `tand(45) = 1`. The zeros and poles are those of `sinpi`, `cospi` and `tanpi` of `x/180` (IEEE 754-2019, 9.2.1):

* `sind(180n)` is a zero with the sign of `x`;
* `cosd(180n + 90)` is `+0`;
* `tand(+180n)` is `+0` for even `n` and `-0` for odd `n`, and `tand(-180n) = -tand(180n)`;
* `tand(180n + 90)` is `+∞` for even `n` and `-∞` for odd `n`.

NaN and infinities give NaN. The statements are `Mathri.Special.Deg.SinDSpec32`, `CosDSpec32` and `TanDSpec32`, and their `…In` for the interval versions, in [`Mathri/Special/Deg/Spec.lean`](../Mathri/Special/Deg/Spec.lean).

## Programs

The correctly rounded and interval programs have no FMA, and serve both kinds of targets; `p0` comes with FMA and without. They work on a word `aw` and, for `sind` and `tand`, put the sign bit of `x` back at the end.

* **Any exponent** (`Mathri/Special/Deg/F32/Wrap.lean`). Below `2^39`, `aw` is the word of `|x|`. From there on `|x| = M·2^e` with `e ≥ 16`, and `2^12 ≡ 1 (mod 45)`, so `M·2^(e - 12j) ≡ |x| (mod 360)` as long as `e - 12j ≥ 3`. Subtracting `12j` from the exponent field, with `j = ((E - 154)·43) >> 9`, gives another binary32, in `[2^27, 2^39)`. Four integer operations and a select, no branch.
* **The reduction** (`Mathri/Special/Deg/F32/Red.lean`), in binary64 on `a`, the binary32 of the word `aw`:

      r  = a - 360·rint(a/360)       from 2^30 on; r = a below
      K  = rint(r·RN(32/45))         -- by the shifter 1.5·2^52
      y  = 32r - 45K                 -- exact, |y| ≤ 22.6
      t  = y/45                      -- the only rounding

  so `t` is `x·128/π - K` at the angle `πa/180`, the argument the kernel of [`mathri_sinf_cr`](sinf.md) takes, within the relative error it allows. One division instead of a product with `RN(1/45)` saves the second rounding.
* **The kernel** at the table entry `K` (`sind`), `K + 64` (`cosd`), or the binary64 quotient of the two (`tand`), rounded to binary32, as for [`sinpif`](pif.md). At a multiple of 90 `t` is zero, and the kernel gives `+0` and `±1`, whose quotient is the right zero or infinity.

**`p0` outside round-to-nearest** (`Mathri/Special/Deg/F32/P0/Any.lean`): `mathri_{sin,cos,tan}df_p0_any` run the same reduction and kernel without FMA in the caller's rounding mode, with no guard, and round the binary64 value to nearest on its words, within an ulp in every mode, with no axiom. Where the mode rounds `K` to the neighbour, so that `|y| > 22.5`, `K` moves back by one. `mathri_*_p0` call it instead of switching the mode.

The value before the last rounding is within `25·2^-54` relative plus `2^-189` for `sind` and `cosd`, and `2^-48` relative plus a term over `|cos|` for `tand` (`Mathri/Special/Deg/F32/Err.lean`). At a binary32 `a` that is no multiple of 90, `|sin·cos| ≥ 2^-156` and `|cos| ≥ 2^-25`.

**`p0` with FMA** (`Mathri/Special/Deg/F32/Fma.lean`): the two roundings to an integer of the reduction, its two exact differences, and the Horner steps of the kernel (that of [`sinpif_p0`](pif.md)) are each one FMA; the rest is the same. Its value before the last rounding is within `200·2^-54` relative plus `2^-188` for `sind` and `cosd`, and `2^-29` relative for `tand`, below half an ulp of binary32, which is all `p0` needs. The FMA-free ladder runs the program above.

## Correct rounding

`cr` rests on `Mathri.TMD.sindf_tmd`, `cosdf_tmd` and `tandf_tmd` ([`Mathri/Special/Deg/F32/CR/TMD.lean`](../Mathri/Special/Deg/F32/CR/TMD.lean)), and `in`, from which `cr` takes the directed modes, on `sindf_in_tmd`, `cosdf_in_tmd` and `tandf_in_tmd` ([`Mathri/Special/Deg/F32/IN/TMD.lean`](../Mathri/Special/Deg/F32/IN/TMD.lean)). One run of [`tools/tmd_dif.c`](../tools/tmd_dif.c) decides all six for every binary32 of `(0, 2^39)`, 1.39·10⁹ inputs each, in 23 minutes of CPU time. The larger inputs need no search, as the program replaces them by one of these.

| Axiom | Hard cases | | Axiom | Hard cases |
|---|---|---|---|---|
| `sindf_tmd` | 127 | | `sindf_in_tmd` | 4 |
| `cosdf_tmd` | 27 | | `cosdf_in_tmd` | 4 |
| `tandf_tmd` | 112 | | `tandf_in_tmd` | 20 |

They are exceptions of the programs, looked up by a perfect hash. Most of those of `sind` and `tand` are one input: at small angles both are `πa/180` to far below an ulp, and with the significand `0xd85141` that product lies within `2^-50.3` relative of a midpoint, in every binade.

The interval versions leave out of their axioms the points where the result is rational, `0`, `±1/2`, `±1` or a pole. The exact numerator `y` and the entry `K` tell them: `y = 0` on an entry `0 mod 64` (`0 mod 32` for `tand`), or `y = ±15`, a third of a table step, next to 30 and 150 degrees modulo 180 (60 and 120 for `cosd`). There both ends are the result itself. `cosd` below `2^-7` returns `[1⁻, 1]`, and `sind` and `tand` below `29·2^-149`, where the result is under half the least subnormal, `[+0, 2^-149]` or its negation.

## Tests

[`tests/ext_deg.c`](../tests/ext_deg.c) compares every name and its SPMD versions with MPFR's `mpfr_sinu`, `mpfr_cosu` and `mpfr_tanu`, in the four rounding modes, on random inputs over the whole range and over `±720`, and at the multiples of 15 degrees where the result is rational, up to `2^127`.
