# `mathri_rerff_*` and `mathri_rerf_*`: `rerf(x) = 1/erf(x)`

The reciprocal of the error function: odd, falling from `+∞` at `+0` to `1`. `±0` give `±∞`, `±∞` give `±1` and NaN
gives NaN. For small `x` it is near `√π/(2x)`, which leaves the finite range for the least subnormal arguments: the
result is then `±∞`. The name is pxfm's (`f_rerff`, `f_rerf`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_rerff` | [-π/2, π/2] | 55.1 / 7.0 | 55.1 / 6.0 | 55.1 / 5.0 | 55.2 / 5.0 |
| | All (log-uniform) | 46.4 / 18.6 | 46.4 / 18.1 | 46.4 / 18.1 | 46.4 / 18.1 |
| `mathri_rerff_cr` | [-π/2, π/2] | 47.7 / 6.0<br>(52.4 / 7.0) | 175 / 176<br>(177 / 176) | 176 / 177<br>(176 / 177) | 188 / 188<br>(188 / 187) |
| | All (log-uniform) | 49.8 / 18.8<br>(52.8 / 18.7) | 174 / 171<br>(174 / 171) | 174 / 171<br>(174 / 172) | 185 / 183<br>(185 / 183) |
| `mathri_rerff_cr_x4` | [-π/2, π/2] | 63.6 / 4.8<br>(64.8 / 5.4) | 164 / 41.4<br>(164 / 41.4) | 164 / 41.7<br>(164 / 41.5) | 165 / 41.2<br>(165 / 41.3) |
| | All (log-uniform) | 64.0 / 6.6<br>(65.7 / 7.4) | 167 / 42.2<br>(167 / 42.1) | 166 / 42.2<br>(167 / 42.2) | 168 / 42.4<br>(168 / 42.3) |
| `mathri_rerff_cr_x8` | [-π/2, π/2] | 88.8 / 7.1<br>(94.5 / 7.0) | 210 / 24.8<br>(210 / 24.8) | 211 / 24.8<br>(211 / 24.9) | 221 / 26.0<br>(221 / 26.2) |
| | All (log-uniform) | 98.8 / 7.7<br>(102 / 7.6) | 219 / 26.0<br>(220 / 26.0) | 223 / 26.3<br>(220 / 26.1) | 233 / 27.6<br>(232 / 27.5) |
| `mathri_rerff_cr_x16` | [-π/2, π/2] | 123 / 6.1<br>(125 / 6.1) | 255 / 15.5<br>(256 / 15.5) | 254 / 15.5<br>(256 / 15.6) | 270 / 16.0<br>(266 / 15.8) |
| | All (log-uniform) | 144 / 7.0<br>(142 / 7.2) | 284 / 17.4<br>(286 / 17.4) | 286 / 17.4<br>(286 / 17.5) | 300 / 17.9<br>(297 / 17.8) |
| `mathri_rerff_in` | [-π/2, π/2] | 66.0 / 8.3<br>(66.4 / 8.3) | 150 / 150<br>(150 / 150) | 152 / 150<br>(150 / 150) | 151 / 150<br>(150 / 150) |
| | All (log-uniform) | 69.7 / 19.8<br>(70.2 / 19.8) | 148 / 146<br>(149 / 146) | 148 / 146<br>(149 / 146) | 148 / 146<br>(149 / 146) |
| `mathri_rerff_in_x4` | [-π/2, π/2] | 74.5 / 6.6<br>(74.8 / 6.6) | 158 / 40.4<br>(159 / 40.4) | 159 / 40.4<br>(159 / 40.5) | 158 / 40.4<br>(158 / 40.4) |
| | All (log-uniform) | 76.0 / 9.4<br>(75.9 / 9.5) | 161 / 41.1<br>(161 / 41.3) | 161 / 41.2<br>(161 / 41.2) | 161 / 41.2<br>(161 / 41.3) |
| `mathri_rerff_in_x8` | [-π/2, π/2] | 106 / 7.2<br>(106 / 7.2) | 188 / 23.2<br>(189 / 23.2) | 189 / 23.1<br>(188 / 23.0) | 189 / 23.3<br>(189 / 23.2) |
| | All (log-uniform) | 117 / 9.1<br>(117 / 9.1) | 199 / 24.6<br>(199 / 24.5) | 199 / 24.5<br>(198 / 24.5) | 199 / 24.6<br>(199 / 24.4) |
| `mathri_rerff_in_x16` | [-π/2, π/2] | 144 / 7.1<br>(142 / 7.1) | 238 / 14.7<br>(239 / 14.8) | 239 / 15.1<br>(238 / 14.9) | 239 / 14.9<br>(238 / 15.0) |
| | All (log-uniform) | 173 / 9.2<br>(174 / 9.1) | 269 / 16.3<br>(268 / 16.3) | 269 / 16.4<br>(268 / 16.3) | 268 / 16.3<br>(269 / 16.3) |
| pxfm `f_rerf` | [-π/2, π/2] | 85.2 / 26.0 | 85.5 / 26.3 | 85.7 / 26.4 | 85.7 / 26.3 |
| | All (log-uniform) | 44.3 / 19.2 | 44.3 / 19.2 | 44.3 / 19.2 | 44.4 / 19.2 |
| `mathri_rerf_p0` | [-π/2, π/2] | 64.2 / 9.9<br>(96.7 / 20.5) | 144 / 145<br>(176 / 179) | 144 / 146<br>(176 / 179) | 144 / 145<br>(176 / 179) |
| | All (log-uniform) | 43.9 / 4.7<br>(44.5 / 5.5) | 125 / 124<br>(128 / 125) | 124 / 124<br>(124 / 125) | 127 / 124<br>(127 / 126) |
| `mathri_rerf_p0_x2` | [-π/2, π/2] | 75.2 / 8.6<br>(99.5 / 15.7) | 158 / 80.0<br>(186 / 95.0) | 158 / 80.0<br>(183 / 93.0) | 158 / 80.0<br>(186 / 94.5) |
| | All (log-uniform) | 41.6 / 3.3<br>(42.4 / 4.3) | 123 / 62.1<br>(125 / 62.6) | 123 / 62.6<br>(125 / 62.5) | 123 / 62.2<br>(125 / 62.5) |
| `mathri_rerf_p0_x4` | [-π/2, π/2] | 110 / 9.9<br>(138 / 15.2) | 194 / 45.2<br>(222 / 54.2) | 194 / 45.2<br>(222 / 54.4) | 194 / 45.2<br>(222 / 54.4) |
| | All (log-uniform) | 66.6 / 4.0<br>(68.2 / 4.5) | 156 / 35.3<br>(159 / 36.6) | 156 / 35.3<br>(159 / 36.6) | 155 / 35.3<br>(159 / 36.6) |
| `mathri_rerf_p0_x8` | [-π/2, π/2] | 129 / 10.0<br>(159 / 14.1) | 225 / 27.1<br>(258 / 31.0) | 225 / 27.0<br>(259 / 31.3) | 225 / 27.0<br>(257 / 31.1) |
| | All (log-uniform) | 76.5 / 4.6<br>(87.0 / 5.3) | 173 / 20.0<br>(182 / 21.3) | 173 / 20.0<br>(182 / 21.4) | 173 / 20.1<br>(182 / 21.4) |

## The binary32 programs

`mathri_rerff_cr` and `mathri_rerff_in` (`Mathri/Special/Rerf/F32/CR/Fn.lean`) are the correctly rounded function and
its interval version, on one binary64 core; the directed rounding modes run the interval version. There is no `_p0`:
the core of a faithful program would be the same quotient.

    1858553·2^-149 ≤ |x| < 31/8     N/K
    |x| < 1858553·2^-149            ±2^200, which overflows
    |x| ≥ 31/8                      ±(1 + 2^-30)

`K` is the polynomial of `mathri_erff_cr` for the cell of `x` ([erff.md](erff.md)), near `erf x`, with the tables of
that function. `N` is `1`, but `1 + 2^-52` for `|x| = 0x1.5ea3dp-7`, whose quotient would otherwise be a midpoint of
binary32.

* A quotient within `2^-49/erf x` of `1/erf x` rounds like it unless a value or a midpoint of binary32 lies between.
  The axiom (`Mathri/Special/Rerf/F32/CR/TMD.lean`) says that this can happen only for the 18 arguments it lists, and
  gives the cell of each. `tools/tmd_rerff_cell.c` decides every binary32 argument of the range with MPFR; its output
  is the list.
* At the listed arguments the kernel checks the quotient itself.
* Up to `1858552·2^-149`, `1/erf x` is past `2^128`; from `31/8` on it is between `1` and `1 + 2^-24`. Both are proved
  without the axiom (`Mathri/Special/Rerf/Real.lean`).

## The binary64 program

`mathri_rerf_p0` (`Mathri/Special/Rerf/F64/Fn.lean`) is within an ulp on every finite nonzero input, or `±∞` where a
value within an ulp of the result is past the largest finite one. No axiom.

    2^-30 ≤ |x| < 95.5/16       s + l near erf |x|
                                e = RN(s + l),  d = s + l - e,  q = RN(1/e)
                                r = (1 - q·e) - q·d
                                q + q·r
    |x| ≥ 95.5/16               1
    |x| < 2^-30                 (√π/2)/|x|

* `s + l` is the first stage of `mathri_erf_cr` ([erf.md](erf.md)), with its tables: within `2^-56` relatively. One
  Newton step from the rounded quotient takes both parts into the result
  (`recip_step` in `Mathri/Special/Rerf/Real.lean`). `1 - q·e` is exact with FMA and by Dekker's product without.
* The quotient `(√π/2)/|x|` is taken of `|x|·2^64`, which is not subnormal, and multiplied by `2^64`: only that last
  product can overflow, exactly where the result does. The next term of `1/erf` is `|x|·√π/6`, below `2^-60` of it.
* From `95.5/16` on, `1/erf x` is within `2^-53` of `1`.

There is no `_cr` and no `_in` in binary64: they need a search of the hardest cases, which has not been made.

## Tests

`tests/ext_rerf.c` compares with MPFR, in the four rounding modes, scalar and SPMD, on random inputs of every magnitude,
the arguments of the axiom, and those on both sides of the overflow and of each change of method
(`tools/check_ext.py`).
