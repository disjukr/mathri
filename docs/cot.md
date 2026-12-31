# `mathri_cot_*`, `mathri_csc_*`, `mathri_sec_*`: binary64 `cot`, `csc`, `sec`

`mathri_cot_p0`, `mathri_csc_p0` and `mathri_sec_p0` are within one ulp of `cos(x)/sin(x)`, `1/sin(x)` and `1/cos(x)` at every finite binary64, with no axiom. `cot` and `csc` give ±∞ at ±0 (division by zero) and where the result overflows, `0 < |x| ≤ 2^-1024`; `sec(±0) = 1`; NaN and ±∞ give NaN. The hardest cases of these functions in binary64 are not known, so there is no `_cr` and no `_in`. The binary32 functions are in [cotf.md](cotf.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Cephes `cot` | [-π/2, π/2] | 132 / 62.5 | 132 / 60.7 | 132 / 61.2 | 132 / 60.5 |
| | All (log-uniform) | 56.4 / 37.9 | 56.9 / 36.0 | 56.3 / 35.8 | 56.4 / 35.8 |
| pxfm `f_cot` | [-π/2, π/2] | 67.0 / 13.4 | 66.9 / 13.7 | 66.9 / 13.7 | 67.0 / 13.7 |
| | All (log-uniform) | 70.5 / 24.1 | 69.8 / 24.0 | 69.9 / 24.0 | 70.5 / 24.2 |
| `mathri_cot_p0` | [-π/2, π/2] | 85.8 / 22.2<br>(87.4 / 22.1) | 172 / 173<br>(170 / 171) | 172 / 173<br>(170 / 171) | 172 / 173<br>(170 / 170) |
| | All (log-uniform) | 91.1 / 27.1<br>(92.4 / 27.1) | 174 / 174<br>(173 / 173) | 175 / 174<br>(173 / 173) | 175 / 174<br>(173 / 173) |
| `mathri_cot_p0_x2` | [-π/2, π/2] | 86.6 / 16.8<br>(86.7 / 16.8) | 170 / 87.2<br>(170 / 88.9) | 170 / 87.3<br>(170 / 89.0) | 170 / 87.3<br>(170 / 89.0) |
| | All (log-uniform) | 147 / 38.9<br>(147 / 38.7) | 229 / 116<br>(228 / 116) | 229 / 116<br>(228 / 116) | 229 / 116<br>(229 / 116) |
| `mathri_cot_p0_x4` | [-π/2, π/2] | 123 / 15.8<br>(123 / 15.9) | 216 / 51.8<br>(216 / 51.6) | 216 / 51.8<br>(216 / 51.6) | 216 / 51.7<br>(216 / 51.7) |
| | All (log-uniform) | 223 / 40.5<br>(225 / 40.4) | 312 / 75.8<br>(313 / 75.8) | 312 / 75.9<br>(313 / 75.8) | 312 / 75.8<br>(313 / 75.8) |
| `mathri_cot_p0_x8` | [-π/2, π/2] | 160 / 15.2<br>(160 / 14.9) | 258 / 31.4<br>(258 / 31.4) | 258 / 31.4<br>(258 / 31.4) | 258 / 31.4<br>(258 / 31.4) |
| | All (log-uniform) | 347 / 37.5<br>(347 / 37.5) | 458 / 56.5<br>(459 / 56.5) | 459 / 56.5<br>(458 / 56.5) | 458 / 56.2<br>(458 / 56.4) |

## The program

The three share one program (`Mathri/Special/Cot/F64/P0`), with FMA and without:

    |x| ≤ 2^-1024      ±∞                                       (cot, csc)
    |x| < 2^-27        1/x (cot, csc), 1 (sec)
    |x| < B            Cody–Waite, then the kernel
    otherwise          Payne–Hanek on |x|, then the kernel, negated for x < 0 where the function is odd

With FMA, `B = 2^30`: the reductions are those of [`mathri_sin_p0`](sin.md), and the kernel takes `sin x` and `cos x` as double-doubles from the first stage of `mathri_sin_cr` (`trig64_quick`). Without FMA, `B = 64`: the reductions and the pair kernel are those of the FMA-free [`mathri_tan_p0`](tan.md). Both pair kernels are within `41·2^-64` relatively. The numerator (`cos x`, or 1) and the denominator are divided as double-doubles, the remainders by FMA (`Mathri.Special.Cot.quotF`) or by split products (`Mathri.Tan.nfTanQ`), which is within `2^-56` of the function, and the last addition rounds once.

Below `2^-27`, `|1/x - f(x)| ≤ 2^-55·|1/x|` for `cot` and `csc`: less than half an ulp, so `RN(1/x)` is within one.

## Tests

`tests/ext_cot.c`, `tests/ext_csc.c` and `tests/ext_sec.c` compare the public names with MPFR (`tools/check_ext.py`).
