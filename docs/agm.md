# `mathri_agmf_*` and `mathri_agm_*`

`agm(x, y)`, the arithmetic-geometric mean of `x, y ≥ 0` (`Mathri.Real.agmR`, Mathlib's `NNReal.agm`): the common
limit of `a, b ← (a + b)/2, √(ab)` from `x, y`. It lies between `x` and `y`. A zero of either sign with a finite
`x ≥ 0` gives `+0`; `+∞` with a positive number or `+∞` gives `+∞`, and with a zero NaN; a negative number, `-∞` or
a NaN gives NaN.

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_agmf_p0` | within 1 ulp | `Mathri.Special.Agm.F32.P0.Gen.certified` |
| `mathri_agm_p6` | within 64 ulp | `Mathri.Special.Agm.F64.P6.Gen.certified` |

No axiom, no FMA: one program of each serves both ladders. A function of two arguments has no searched hardest cases, so
there is no `_cr` or `_in`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_agm_p6` | (0, π/2]² | 241 / 73.4<br>(241 / 73.8) | 326 / 326<br>(327 / 327) | 323 / 324<br>(327 / 326) | 323 / 324<br>(327 / 327) |
| | All (log-uniform) | 247 / 74.8<br>(247 / 74.8) | 333 / 333<br>(333 / 332) | 330 / 331<br>(333 / 333) | 330 / 331<br>(332 / 332) |
| `mathri_agm_p6_x2` | (0, π/2]² | 247 / 34.2<br>(247 / 34.1) | 340 / 167<br>(335 / 166) | 335 / 167<br>(335 / 166) | 339 / 167<br>(335 / 166) |
| | All (log-uniform) | 247 / 34.2<br>(246 / 34.2) | 340 / 167<br>(335 / 166) | 337 / 167<br>(335 / 166) | 335 / 167<br>(334 / 166) |
| `mathri_agm_p6_x4` | (0, π/2]² | 269 / 31.8<br>(269 / 31.7) | 367 / 90.0<br>(367 / 89.0) | 366 / 88.8<br>(366 / 89.0) | 366 / 89.0<br>(366 / 88.9) |
| | All (log-uniform) | 270 / 32.0<br>(269 / 31.6) | 366 / 89.9<br>(366 / 88.9) | 366 / 89.2<br>(366 / 89.4) | 367 / 89.2<br>(366 / 89.0) |
| `mathri_agm_p6_x8` | (0, π/2]² | 281 / 27.4<br>(280 / 27.5) | 394 / 48.7<br>(393 / 48.4) | 395 / 48.2<br>(394 / 48.3) | 395 / 48.4<br>(395 / 48.3) |
| | All (log-uniform) | 281 / 27.4<br>(282 / 27.4) | 395 / 48.5<br>(395 / 48.3) | 394 / 48.1<br>(396 / 48.4) | 395 / 48.4<br>(394 / 48.3) |
| `mathri_agmf_p0` | (0, π/2]² | 172 / 35.2<br>(172 / 35.0) | 256 / 256<br>(256 / 256) | 256 / 255<br>(256 / 255) | 256 / 255<br>(256 / 255) |
| | All (log-uniform) | 172 / 34.5<br>(172 / 32.9) | 256 / 256<br>(256 / 255) | 256 / 255<br>(256 / 256) | 256 / 255<br>(256 / 255) |
| `mathri_agmf_p0_x4` | (0, π/2]² | 182 / 16.1<br>(182 / 16.1) | 272 / 69.0<br>(275 / 69.0) | 272 / 69.0<br>(275 / 69.0) | 273 / 69.0<br>(275 / 69.0) |
| | All (log-uniform) | 182 / 16.1<br>(182 / 16.1) | 275 / 69.0<br>(275 / 69.0) | 275 / 69.0<br>(275 / 69.0) | 275 / 69.0<br>(275 / 69.1) |
| `mathri_agmf_p0_x8` | (0, π/2]² | 209 / 15.3<br>(207 / 15.2) | 312 / 37.3<br>(309 / 37.2) | 313 / 37.3<br>(311 / 37.1) | 310 / 37.3<br>(311 / 37.3) |
| | All (log-uniform) | 208 / 15.2<br>(209 / 15.2) | 313 / 37.3<br>(312 / 37.4) | 312 / 37.3<br>(312 / 37.3) | 311 / 37.1<br>(312 / 37.3) |
| `mathri_agmf_p0_x16` | (0, π/2]² | 313 / 19.3<br>(313 / 19.2) | 446 / 27.6<br>(447 / 27.5) | 448 / 27.4<br>(447 / 27.6) | 447 / 27.5<br>(446 / 27.5) |
| | All (log-uniform) | 313 / 19.3<br>(312 / 19.3) | 446 / 27.5<br>(446 / 27.5) | 447 / 27.5<br>(447 / 27.5) | 446 / 27.5<br>(446 / 27.6) |

## `mathri_agmf_p0`

In binary64 (`Mathri/Special/Agm/F32/Fn.lean`), without a branch on the values:

    a, b = x, y
    9 times: a, b ← a/2 + b/2, √(ab)
    r = min(a/2 + b/2, max(x, y))      rounded once to binary32

The number of steps is fixed, for the worst ratio of the arguments, `2^277`. The proof
(`Mathri/Special/Agm/Loop.lean`, `it_ok`) needs three facts of the mean (`Mathri/Special/Real/Agm.lean`):

- it is monotone and homogeneous, so moving both arguments by a relative `δ` moves it by at most `δ`
  (`agmR_perturb`): a step rounded to within `4·2^-53` costs no more than that;
- a step leaves it unchanged (`agmR_step`);
- it lies between the arguments, and a ratio of at most `R` between them becomes `(1 + R)/(2√R)` after a step
  (`ratio_step`). The bounds `2^277, 2^138, 2^69, 2^34, 65537, 129, 6, 23/16, 521/512, 1 + 2^-14.7` are checked by
  `norm_num` (`ch32_ok`), and the last arithmetic mean is within `2^-30` of the limit.

In all, within `2^-29`, relative, before the one rounding. The clamp to the larger argument loses nothing and keeps
the result finite.

## `mathri_agm_p6`

`Mathri/Special/Agm/F64/Fn.lean`, on two selects of constants: `S = 2^580` where both arguments are below `2^-500`, else
`2^-20`, so that nothing overflows and only a negligible argument is rounded in the subnormal range:

    a, b = S/2·x + S/2·y, (√x·S)·√y
    12 times: a, b ← a/2 + b/2, √a·√b
    r = min(a/2 + b/2, S·max(x, y))/S

The product `ab` could leave the format, `√a·√b` cannot; it costs a second square root and an error of 3 rounded
operations. The ratio starts at `2^2098` at worst. The first step is within `5·2^-53`, relative
(`am_first`, `gm_first`), each other within `4·2^-53`, and the last scaling rounds once, where the result may be
subnormal: in all below 58 ulp (`kerW_ok`), hence `p6`. In 600,000 random pairs the largest error seen was 4.5 ulp;
the bound adds the worst case of every step.
