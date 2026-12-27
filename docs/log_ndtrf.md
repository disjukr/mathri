# `mathri_log_ndtrf_*`: binary32 `log_ndtr`

`log_ndtr x = log Φ(x)`, the logarithm of the standard normal distribution function `Φ(x) = 1/√(2π)·∫_(-∞)^x e^(-t²/2) dt`. It is accurate in both tails: about `-x²/2` for `x → -∞`, and about `-(1 - Φ(x))` for `x → +∞`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_log_ndtrf_p0` | [-π/2, π/2] | 204 / 70.4<br>(204 / 70.4) | 281 / 281<br>(282 / 281) | 282 / 281<br>(282 / 281) | 282 / 281<br>(282 / 281) |
| | All (log-uniform) | 102 / 44.1<br>(102 / 44.2) | 185 / 185<br>(184 / 185) | 185 / 185<br>(184 / 185) | 185 / 185<br>(184 / 185) |
| `mathri_log_ndtrf_p0_x4` | [-π/2, π/2] | 477 / 100<br>(477 / 100) | 561 / 141<br>(561 / 141) | 561 / 141<br>(562 / 141) | 561 / 141<br>(562 / 141) |
| | All (log-uniform) | 256 / 54.1<br>(256 / 54.1) | 340 / 86.1<br>(341 / 86.2) | 340 / 86.1<br>(340 / 86.2) | 341 / 86.2<br>(340 / 86.2) |
| `mathri_log_ndtrf_p0_x8` | [-π/2, π/2] | 810 / 97.9<br>(809 / 98.1) | 910 / 113<br>(912 / 113) | 910 / 113<br>(911 / 112) | 911 / 112<br>(911 / 113) |
| | All (log-uniform) | 520 / 61.9<br>(520 / 61.8) | 621 / 76.2<br>(620 / 76.1) | 620 / 76.0<br>(620 / 76.2) | 621 / 76.0<br>(619 / 75.9) |
| `mathri_log_ndtrf_p0_x16` | [-π/2, π/2] | 1603 / 99.0<br>(1601 / 98.9) | 1705 / 106<br>(1708 / 106) | 1707 / 106<br>(1708 / 106) | 1703 / 106<br>(1704 / 106) |
| | All (log-uniform) | 1209 / 74.8<br>(1212 / 74.7) | 1316 / 81.8<br>(1317 / 81.8) | 1312 / 81.7<br>(1317 / 81.8) | 1314 / 81.7<br>(1316 / 81.8) |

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

`erfc`, `log1p` and `log` are the bodies of `mathri_erfc_p0`, `mathri_log1p_p0` and `mathri_log_p1` in their FMA-free versions, called as functions; the proof uses only their promises. The program has no FMA: the same code serves both ladders. The last input in range, whose result rounds to the largest finite binary32, and the overflow have branches of their own.

## The proof

- `Φ(x) = erfc(-x/√2)/2` (`Mathri.Special.LogNdtr.ndtrR_eq`), from the definition as an integral.
- Rounding `C·a` moves the argument of `erfc` by a relative `2^-51`, and `erfc` by `2^-36` at most for `a/√2 ≤ 22` (`erfc_rel`): `erfc T = e^(-T²)·erfcx T`, with the slope of `erfcx` at most `2/√π` and `erfcx T ≥ 1/100`.
- `|log W| ≥ 1/2` for `W ≤ 1/2`, and `|log(1 - W)| ≥ W`, so neither logarithm amplifies that by more than 4 (`log_rel`, `log1p_rel`).
- Below `-30`, `log Φ(-a) = -a²/2 + log((1 - u + 3u² - …)/(a√(2π)))`. The asymptotic expansion errs by less than its next term `15u³` (`FloatLib.Numerics.sum_erfcxTerm_le`), `10^-7` against a result of at least 450 in magnitude (`logNdtr_far`).

## Tests

`tests/ext_log_ndtr.c` compares the printed C with MPFR on random inputs and at the ends of the program's branches, in RN, RD, RU and RZ, the SPMD versions included:

    tools/leanw.py python3 tools/mini_emit.py build/mini LogNdtr && tools/check_ext.py --c build/mini log_ndtr
