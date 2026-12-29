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
| `mathri_rerff_cr` | [-π/2, π/2] | 46.2 / 8.0<br>(50.3 / 8.0) | 171 / 172<br>(171 / 172) | 172 / 172<br>(172 / 172) | 183 / 184<br>(183 / 183) |
| | All (log-uniform) | 48.9 / 19.1<br>(52.1 / 19.2) | 173 / 171<br>(174 / 171) | 173 / 170<br>(174 / 171) | 183 / 183<br>(184 / 182) |
| `mathri_rerff_cr_x4` | [-π/2, π/2] | 74.8 / 6.8<br>(77.5 / 7.9) | 174 / 44.2<br>(175 / 44.4) | 174 / 44.4<br>(175 / 44.6) | 176 / 44.4<br>(175 / 44.6) |
| | All (log-uniform) | 76.1 / 8.6<br>(78.6 / 9.7) | 175 / 44.9<br>(176 / 44.6) | 176 / 44.9<br>(176 / 44.7) | 177 / 44.8<br>(177 / 44.7) |
| `mathri_rerff_cr_x8` | [-π/2, π/2] | 114 / 8.0<br>(115 / 8.3) | 229 / 27.1<br>(229 / 27.2) | 230 / 27.3<br>(230 / 27.3) | 240 / 28.2<br>(240 / 28.4) |
| | All (log-uniform) | 117 / 9.2<br>(121 / 9.5) | 233 / 27.7<br>(232 / 27.7) | 234 / 27.9<br>(234 / 27.8) | 244 / 28.9<br>(244 / 28.9) |
| `mathri_rerff_cr_x16` | [-π/2, π/2] | 149 / 7.4<br>(167 / 8.2) | 288 / 17.4<br>(287 / 17.4) | 288 / 17.2<br>(287 / 17.5) | 296 / 17.8<br>(298 / 17.9) |
| | All (log-uniform) | 169 / 8.5<br>(180 / 9.4) | 316 / 19.2<br>(315 / 19.3) | 317 / 19.0<br>(316 / 19.3) | 325 / 19.6<br>(326 / 19.6) |
| `mathri_rerff_in` | [-π/2, π/2] | 65.4 / 9.4<br>(65.3 / 9.4) | 146 / 146<br>(146 / 146) | 146 / 146<br>(146 / 146) | 146 / 146<br>(146 / 146) |
| | All (log-uniform) | 67.2 / 20.6<br>(67.3 / 20.5) | 148 / 145<br>(148 / 147) | 148 / 145<br>(149 / 147) | 148 / 145<br>(149 / 147) |
| `mathri_rerff_in_x4` | [-π/2, π/2] | 88.2 / 8.9<br>(88.2 / 8.9) | 171 / 43.6<br>(174 / 43.5) | 172 / 43.2<br>(174 / 43.7) | 170 / 44.2<br>(174 / 44.0) |
| | All (log-uniform) | 89.1 / 11.7<br>(89.0 / 11.7) | 173 / 44.3<br>(173 / 44.1) | 173 / 44.2<br>(173 / 44.3) | 173 / 44.4<br>(173 / 44.3) |
| `mathri_rerff_in_x8` | [-π/2, π/2] | 130 / 9.3<br>(130 / 9.3) | 207 / 25.5<br>(207 / 25.6) | 206 / 25.6<br>(207 / 25.5) | 205 / 25.6<br>(207 / 25.5) |
| | All (log-uniform) | 135 / 11.8<br>(136 / 11.9) | 212 / 26.4<br>(212 / 26.5) | 211 / 26.5<br>(212 / 26.5) | 212 / 26.5<br>(211 / 26.5) |
| `mathri_rerff_in_x16` | [-π/2, π/2] | 172 / 8.8<br>(172 / 8.9) | 269 / 16.8<br>(268 / 16.8) | 269 / 16.8<br>(268 / 16.8) | 269 / 16.7<br>(269 / 16.8) |
| | All (log-uniform) | 204 / 10.9<br>(204 / 11.0) | 297 / 18.1<br>(297 / 18.2) | 298 / 18.1<br>(297 / 18.1) | 297 / 18.2<br>(297 / 18.2) |
| pxfm `f_rerf` | [-π/2, π/2] | 85.2 / 26.0 | 85.5 / 26.3 | 85.7 / 26.4 | 85.7 / 26.3 |
| | All (log-uniform) | 44.3 / 19.2 | 44.3 / 19.2 | 44.3 / 19.2 | 44.4 / 19.2 |
| `mathri_rerf_p0` | [-π/2, π/2] | 70.6 / 12.9<br>(98.8 / 21.3) | 151 / 150<br>(179 / 182) | 150 / 150<br>(179 / 182) | 150 / 150<br>(179 / 182) |
| | All (log-uniform) | 44.1 / 5.5<br>(44.5 / 5.0) | 127 / 124<br>(127 / 125) | 127 / 125<br>(125 / 125) | 127 / 127<br>(125 / 126) |
| `mathri_rerf_p0_x2` | [-π/2, π/2] | 85.8 / 12.4<br>(107 / 18.7) | 165 / 85.6<br>(191 / 97.3) | 165 / 85.5<br>(191 / 97.2) | 165 / 84.5<br>(191 / 97.4) |
| | All (log-uniform) | 41.9 / 3.8<br>(42.8 / 4.3) | 124 / 62.4<br>(125 / 62.8) | 124 / 62.4<br>(125 / 62.8) | 124 / 61.9<br>(125 / 62.8) |
| `mathri_rerf_p0_x4` | [-π/2, π/2] | 123 / 12.6<br>(151 / 18.6) | 214 / 50.7<br>(237 / 57.9) | 214 / 50.6<br>(237 / 57.8) | 213 / 50.6<br>(237 / 58.0) |
| | All (log-uniform) | 68.1 / 4.7<br>(69.9 / 5.8) | 160 / 36.6<br>(161 / 37.4) | 160 / 36.6<br>(160 / 37.1) | 160 / 36.6<br>(161 / 37.2) |
| `mathri_rerf_p0_x8` | [-π/2, π/2] | 156 / 12.6<br>(182 / 17.1) | 251 / 31.1<br>(288 / 35.0) | 250 / 31.2<br>(287 / 35.1) | 251 / 31.1<br>(286 / 35.1) |
| | All (log-uniform) | 85.0 / 5.3<br>(90.4 / 6.0) | 184 / 21.5<br>(189 / 22.8) | 184 / 21.5<br>(188 / 22.8) | 184 / 21.5<br>(188 / 22.8) |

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
