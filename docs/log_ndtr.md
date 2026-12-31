# `mathri_log_ndtr_*`: binary64 `log_ndtr`

`log_ndtr x = log Φ(x)`, the logarithm of the standard normal distribution function. The binary32 function is in [log_ndtrf.md](log_ndtrf.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_log_ndtr_p5` | [-π/2, π/2] | 234 / 96.4<br>(235 / 96.3) | 315 / 314<br>(315 / 314) | 315 / 314<br>(315 / 314) | 315 / 314<br>(315 / 314) |
| | All (log-uniform) | 40.7 / 29.2<br>(40.9 / 29.2) | 129 / 131<br>(129 / 131) | 129 / 131<br>(129 / 131) | 129 / 131<br>(129 / 130) |
| `mathri_log_ndtr_p5_x2` | [-π/2, π/2] | 400 / 151<br>(400 / 151) | 488 / 245<br>(487 / 245) | 488 / 245<br>(487 / 244) | 485 / 243<br>(487 / 244) |
| | All (log-uniform) | 90.8 / 29.1<br>(90.5 / 28.9) | 176 / 88.5<br>(176 / 88.8) | 176 / 88.7<br>(175 / 87.8) | 170 / 85.8<br>(176 / 88.9) |
| `mathri_log_ndtr_p5_x4` | [-π/2, π/2] | 821 / 186<br>(825 / 187) | 915 / 226<br>(917 / 227) | 916 / 227<br>(918 / 227) | 916 / 227<br>(918 / 227) |
| | All (log-uniform) | 157 / 28.2<br>(157 / 28.2) | 245 / 58.8<br>(246 / 59.1) | 245 / 58.8<br>(247 / 59.1) | 245 / 58.7<br>(247 / 59.0) |
| `mathri_log_ndtr_p5_x8` | [-π/2, π/2] | 1641 / 199<br>(1624 / 198) | 1745 / 217<br>(1740 / 216) | 1742 / 217<br>(1742 / 217) | 1745 / 217<br>(1739 / 216) |
| | All (log-uniform) | 273 / 31.1<br>(269 / 30.7) | 374 / 45.9<br>(374 / 45.8) | 375 / 45.8<br>(374 / 45.9) | 374 / 45.8<br>(374 / 45.7) |

## What it promises

`mathri_log_ndtr_p5(x)` is within 32 ulp of `log Φ(x)` for every finite binary64 `x` with `log Φ(x) > -2^1024` (`x ≥ -0x1.6a09e667f3bccp+512`), subnormal results included (from `x ≈ 37.5` on), and `-∞` below (`Mathri.Special.LogNdtr.F64.P5.Gen.p5`). `+∞` gives `+0`, `-∞` gives `-∞`, NaN gives NaN. There is no axiom. The public names start at `_p5`: no program is proved more accurate, and no search of the hardest cases was made for a `_cr`.

## The program

The program (`Mathri/Special/LogNdtr/F64/Fn.lean`) is proved in round-to-nearest, which the C sets for the call. It calls the bodies of `mathri_erfcx_p3`, `mathri_exp_p0`, `mathri_log1p_p0` and `mathri_log_p1`, with FMA or without; these bodies are the only difference between the two ladders (with FMA, `erfcx` runs on `exp_p0` and on the rows of `erfc_p0` with FMA). With `a = |x|` and `H = erfcx(C·a)/2`, `C ≈ 1/√2`:

    a < 2^-60:       y = -log 2
    0 < x < 7/8:     y = log1p(-exp(-(a·(a/2)))·H)
    7/8 ≤ x < 39:    y = log1p(-exp(-2·Xh)·((1 + t·(1 + t·(1/2 + t/6)))·H)),  (a/2)² ≈ Xh + Xl, t = -2·Xl
    39 ≤ x:          y = -0
    x < 0:           y = log H - a·(a/2)

`Φ(-a) = e^(-a²/2)·erfcx(a/√2)/2`, and `erfcx` is well conditioned where `erfc(a/√2)` multiplies the error of its argument by `a²`. For `x < 0` the exponential drops out of the logarithm: `log Φ(-a) = log H - a²/2`, two terms of one sign, so that the rounding of `a²` costs half an ulp however large `a` is. For `x ≥ 7/8` the square is an exact head and a tail, as in `erfcx`. The last input in range, whose `a²/2` rounds within an ulp of the overflow, has a constant.

## The proof

In units of `2^-52` relative to the result (an ulp is at least half a unit):

- `halfM_spec`: `H` is within 6.75 of `erfcx(a/√2)/2`, 4 from `erfcx` and 2.7 from its argument (`erfcx_arg`);
- `negM_spec` (`x < 0`): 6.75/0.693 from `H`, 2 from `log`, 1/2 for each of the two last operations: 12.8;
- `phiSM_spec`, `phiBM_spec` (`x > 0`): `Φ(-a)` within 8.7 and 9.7; the logarithm multiplies that by at most 1.5 and 1.3 (`log1m_near`), and `log1p` adds 1: 14.1 at most, and less than 4 ulp more where the result is subnormal.

## Tests

`tests/ext_log_ndtr.c` compares it with MPFR over the whole range, next to every branch, at the overflow and for subnormal results, in the scalar and SPMD versions and the four rounding modes.
