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
| `mathri_cot_p0` | [-π/2, π/2] | 85.8 / 22.2<br>(85.8 / 22.2) | 172 / 173<br>(172 / 173) | 172 / 173<br>(172 / 174) | 172 / 173<br>(172 / 173) |
| | All (log-uniform) | 93.6 / 30.7<br>(93.8 / 30.5) | 178 / 179<br>(176 / 177) | 176 / 178<br>(177 / 177) | 177 / 179<br>(175 / 177) |
| `mathri_cot_p0_x2` | [-π/2, π/2] | 86.9 / 16.6<br>(87.0 / 16.6) | 171 / 87.2<br>(171 / 87.1) | 170 / 87.2<br>(170 / 87.2) | 171 / 87.2<br>(170 / 87.1) |
| | All (log-uniform) | 147 / 38.5<br>(146 / 38.5) | 232 / 117<br>(232 / 117) | 232 / 117<br>(229 / 116) | 229 / 116<br>(231 / 117) |
| `mathri_cot_p0_x4` | [-π/2, π/2] | 124 / 16.6<br>(126 / 16.9) | 217 / 52.0<br>(216 / 52.1) | 217 / 52.0<br>(216 / 52.2) | 217 / 52.1<br>(217 / 52.0) |
| | All (log-uniform) | 226 / 41.0<br>(225 / 40.8) | 311 / 75.8<br>(311 / 75.8) | 311 / 75.8<br>(311 / 75.9) | 311 / 75.8<br>(311 / 75.7) |
| `mathri_cot_p0_x8` | [-π/2, π/2] | 160 / 15.2<br>(160 / 15.2) | 260 / 31.5<br>(260 / 31.5) | 260 / 31.5<br>(260 / 31.6) | 260 / 31.6<br>(260 / 31.5) |
| | All (log-uniform) | 352 / 38.1<br>(352 / 38.3) | 459 / 56.6<br>(459 / 56.5) | 459 / 56.6<br>(459 / 56.6) | 458 / 56.6<br>(459 / 56.6) |

## The program

The three share one program without FMA (`Mathri/Special/Cot/F64/P0`), for both ladders:

    |x| ≤ 2^-1024      ±∞                                       (cot, csc)
    |x| < 2^-27        1/x (cot, csc), 1 (sec)
    |x| < 64           Cody–Waite, then the kernel
    otherwise          Payne–Hanek on |x|, then the kernel, negated for x < 0 where the function is odd

The reductions and the kernel are those of the FMA-free [`mathri_tan_p0`](tan.md): the pair kernel of `mathri_sin_cr` gives `sin x` and `cos x` as double-doubles within `41·2^-64` relatively. The numerator (`cos x`, or 1) and the denominator are divided as double-doubles, which is within `2^-56` of the function (`Mathri.Tan.tqn_spec`), and the last addition rounds once.

Below `2^-27`, `|1/x - f(x)| ≤ 2^-55·|1/x|` for `cot` and `csc`: less than half an ulp, so `RN(1/x)` is within one.

## Tests

`tests/ext_cot.c`, `tests/ext_csc.c` and `tests/ext_sec.c` compare the public names with MPFR (`tools/check_ext.py`).
