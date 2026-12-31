# `mathri_log_ndtrf_*`: binary32 `log_ndtr`

`log_ndtr x = log Φ(x)`, the logarithm of the standard normal distribution function `Φ(x) = 1/√(2π)·∫_(-∞)^x e^(-t²/2) dt`. It is accurate in both tails: about `-x²/2` for `x → -∞`, and about `-(1 - Φ(x))` for `x → +∞`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_log_ndtrf_p0` | [-π/2, π/2] | 205 / 69.6<br>(204 / 69.7) | 282 / 281<br>(283 / 283) | 282 / 281<br>(283 / 283) | 282 / 281<br>(284 / 283) |
| | All (log-uniform) | 103 / 43.4<br>(103 / 43.5) | 185 / 185<br>(185 / 185) | 185 / 185<br>(185 / 185) | 185 / 185<br>(185 / 185) |
| `mathri_log_ndtrf_p0_x4` | [-π/2, π/2] | 483 / 100<br>(484 / 100) | 566 / 143<br>(566 / 143) | 567 / 143<br>(566 / 143) | 566 / 143<br>(567 / 143) |
| | All (log-uniform) | 254 / 53.4<br>(254 / 53.4) | 338 / 85.6<br>(339 / 85.8) | 338 / 85.7<br>(339 / 85.7) | 338 / 85.9<br>(339 / 85.8) |
| `mathri_log_ndtrf_p0_x8` | [-π/2, π/2] | 797 / 93.7<br>(797 / 93.8) | 892 / 111<br>(897 / 111) | 892 / 111<br>(897 / 111) | 892 / 111<br>(898 / 111) |
| | All (log-uniform) | 507 / 59.4<br>(506 / 59.5) | 603 / 74.2<br>(604 / 74.3) | 604 / 74.3<br>(604 / 74.4) | 604 / 74.2<br>(605 / 74.6) |
| `mathri_log_ndtrf_p0_x16` | [-π/2, π/2] | 1553 / 95.2<br>(1549 / 95.1) | 1660 / 103<br>(1657 / 103) | 1661 / 103<br>(1657 / 103) | 1660 / 103<br>(1656 / 103) |
| | All (log-uniform) | 1128 / 69.2<br>(1129 / 69.4) | 1240 / 77.0<br>(1239 / 77.0) | 1240 / 77.1<br>(1241 / 77.1) | 1240 / 77.2<br>(1238 / 77.1) |

## What it promises

`mathri_log_ndtrf_p0` is within an ulp of `log Φ(x)` for every finite binary32 with `log Φ(x) > -2^128`, down to `x = -0x1.6a09e6p+64` (`Mathri.Special.LogNdtr.F32.P0.Gen.p0`); below, the result overflows to `-∞`. `+∞` gives `+0`, `-∞` gives `-∞`, NaN gives NaN. From `x = 14.25` on, `-2^-150 < log Φ(x) < 0` and the result is `-0`. The theorem uses no axiom beyond Lean's three. It is proved in round-to-nearest, which the C sets for the call.

There is no `_cr` and no `_in`: the kernel's error, about `2^-36`, is too large for a table-maker's-dilemma axiom with a short list of exceptions, and no search was made. Every other name `mathri_log_ndtrf_pN` runs `_p0`.

## The program

On `a = |x|`, in binary64, rounded once to binary32 (`Mathri/Special/LogNdtr/F32/P0/Fn.lean`):

    x ≥ 14.25:            y = -2^-200
    -30 < x < 14.25:      w = erfc(C·a)/2                          C ≈ 1/√2
                          y = log1p(-w)  (x ≥ 0),   log w  (x < 0)
    x ≤ -30:              u = 1/(a·a),  q = (C'/a)·(1 - u·(1 - 3u))   C' ≈ 1/√(2π)
                          y = log q - (a·a)/2

`erfc`, `log1p` and `log` are the bodies of `mathri_erfc_p0`, `mathri_log1p_p0` and `mathri_log_p1` (the last two with FMA or without), called as functions; the proof uses only their promises. These calls are the only difference between the two ladders. The last input in range, whose result rounds to the largest finite binary32, and the overflow have branches of their own.

## The proof

- `Φ(x) = erfc(-x/√2)/2` (`Mathri.Special.LogNdtr.ndtrR_eq`), from the definition as an integral.
- Rounding `C·a` moves the argument of `erfc` by a relative `2^-51`, and `erfc` by `2^-36` at most for `a/√2 ≤ 22` (`erfc_rel`): `erfc T = e^(-T²)·erfcx T`, with the slope of `erfcx` at most `2/√π` and `erfcx T ≥ 1/100`.
- `|log W| ≥ 1/2` for `W ≤ 1/2`, and `|log(1 - W)| ≥ W`, so neither logarithm amplifies that by more than 4 (`log_rel`, `log1p_rel`).
- Below `-30`, `log Φ(-a) = -a²/2 + log((1 - u + 3u² - …)/(a√(2π)))`. The asymptotic expansion errs by less than its next term `15u³` (`FloatLib.Numerics.sum_erfcxTerm_le`), `10^-7` against a result of at least 450 in magnitude (`logNdtr_far`).

## Tests

`tests/ext_log_ndtr.c` compares the printed C with MPFR on random inputs and at the ends of the program's branches, in RN, RD, RU and RZ, the SPMD versions included:

    tools/leanw.py python3 tools/mini_emit.py build/mini LogNdtr && tools/check_ext.py --c build/mini log_ndtr
