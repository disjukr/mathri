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
| `mathri_rerff_cr` | [-π/2, π/2] | 47.6 / 6.0<br>(52.2 / 7.0) | 176 / 176<br>(176 / 176) | 176 / 177<br>(176 / 177) | 188 / 188<br>(188 / 187) |
| | All (log-uniform) | 50.0 / 18.6<br>(53.2 / 18.8) | 174 / 172<br>(174 / 172) | 175 / 172<br>(175 / 172) | 185 / 183<br>(185 / 183) |
| `mathri_rerff_cr_x4` | [-π/2, π/2] | 62.8 / 4.6<br>(64.8 / 5.4) | 164 / 41.5<br>(164 / 41.6) | 164 / 41.4<br>(164 / 41.6) | 165 / 41.6<br>(165 / 41.5) |
| | All (log-uniform) | 63.6 / 6.6<br>(66.2 / 7.3) | 166 / 42.3<br>(166 / 42.3) | 166 / 42.4<br>(166 / 42.3) | 167 / 42.3<br>(167 / 42.2) |
| `mathri_rerff_cr_x8` | [-π/2, π/2] | 92.6 / 6.8<br>(95.0 / 6.6) | 208 / 24.6<br>(208 / 24.7) | 209 / 24.8<br>(209 / 24.8) | 219 / 25.9<br>(219 / 26.0) |
| | All (log-uniform) | 93.0 / 7.0<br>(99.2 / 7.0) | 221 / 26.5<br>(221 / 26.7) | 222 / 26.6<br>(222 / 26.6) | 231 / 27.9<br>(232 / 27.9) |
| `mathri_rerff_cr_x16` | [-π/2, π/2] | 121 / 5.4<br>(123 / 5.4) | 249 / 15.3<br>(253 / 15.2) | 254 / 15.3<br>(255 / 15.3) | 264 / 15.8<br>(263 / 15.6) |
| | All (log-uniform) | 142 / 6.4<br>(141 / 6.6) | 280 / 17.0<br>(282 / 17.0) | 284 / 17.1<br>(283 / 17.0) | 294 / 17.6<br>(293 / 17.4) |
| `mathri_rerff_in` | [-π/2, π/2] | 66.5 / 8.4<br>(66.6 / 8.4) | 151 / 150<br>(151 / 150) | 151 / 150<br>(151 / 151) | 151 / 150<br>(151 / 150) |
| | All (log-uniform) | 70.2 / 19.4<br>(70.2 / 19.4) | 148 / 147<br>(148 / 147) | 148 / 147<br>(148 / 147) | 148 / 147<br>(148 / 147) |
| `mathri_rerff_in_x4` | [-π/2, π/2] | 74.0 / 6.6<br>(74.1 / 6.6) | 161 / 41.5<br>(161 / 41.2) | 161 / 41.5<br>(161 / 41.2) | 161 / 41.5<br>(161 / 41.2) |
| | All (log-uniform) | 75.7 / 9.4<br>(75.7 / 9.4) | 164 / 41.8<br>(164 / 41.9) | 164 / 41.9<br>(164 / 42.0) | 164 / 41.8<br>(164 / 41.8) |
| `mathri_rerff_in_x8` | [-π/2, π/2] | 105 / 6.8<br>(106 / 6.8) | 187 / 23.4<br>(185 / 23.1) | 186 / 22.9<br>(186 / 23.4) | 186 / 23.1<br>(185 / 23.3) |
| | All (log-uniform) | 114 / 8.9<br>(115 / 8.9) | 193 / 24.0<br>(192 / 24.0) | 192 / 24.0<br>(192 / 24.0) | 192 / 24.0<br>(192 / 24.0) |
| `mathri_rerff_in_x16` | [-π/2, π/2] | 139 / 6.7<br>(138 / 6.6) | 225 / 14.6<br>(225 / 14.6) | 225 / 14.7<br>(225 / 14.5) | 224 / 14.7<br>(224 / 14.5) |
| | All (log-uniform) | 170 / 8.7<br>(170 / 8.7) | 256 / 16.0<br>(256 / 16.0) | 256 / 16.1<br>(256 / 16.0) | 256 / 16.1<br>(256 / 16.0) |
| pxfm `f_rerf` | [-π/2, π/2] | 85.2 / 26.0 | 85.5 / 26.3 | 85.7 / 26.4 | 85.7 / 26.3 |
| | All (log-uniform) | 44.3 / 19.2 | 44.3 / 19.2 | 44.3 / 19.2 | 44.4 / 19.2 |
| `mathri_rerf_p0` | [-π/2, π/2] | 64.3 / 9.6<br>(97.1 / 20.5) | 145 / 147<br>(177 / 180) | 145 / 146<br>(177 / 180) | 145 / 146<br>(177 / 180) |
| | All (log-uniform) | 44.0 / 4.7<br>(44.6 / 5.5) | 127 / 128<br>(128 / 128) | 127 / 128<br>(128 / 128) | 127 / 128<br>(128 / 127) |
| `mathri_rerf_p0_x2` | [-π/2, π/2] | 75.8 / 8.7<br>(99.0 / 15.7) | 157 / 80.4<br>(183 / 93.1) | 157 / 80.1<br>(183 / 93.2) | 157 / 80.2<br>(183 / 93.2) |
| | All (log-uniform) | 41.8 / 3.4<br>(42.5 / 4.3) | 124 / 62.4<br>(125 / 63.1) | 124 / 62.3<br>(125 / 63.1) | 124 / 62.4<br>(125 / 63.1) |
| `mathri_rerf_p0_x4` | [-π/2, π/2] | 112 / 9.4<br>(138 / 15.2) | 195 / 45.6<br>(221 / 53.7) | 196 / 45.6<br>(221 / 53.6) | 196 / 45.6<br>(220 / 53.7) |
| | All (log-uniform) | 66.3 / 3.8<br>(68.5 / 4.5) | 155 / 35.3<br>(159 / 36.9) | 155 / 35.4<br>(159 / 36.8) | 155 / 35.2<br>(159 / 36.8) |
| `mathri_rerf_p0_x8` | [-π/2, π/2] | 125 / 9.2<br>(159 / 13.8) | 225 / 27.2<br>(255 / 31.7) | 225 / 27.2<br>(255 / 31.6) | 225 / 27.2<br>(256 / 31.5) |
| | All (log-uniform) | 83.4 / 4.6<br>(87.3 / 5.1) | 176 / 20.6<br>(178 / 21.4) | 176 / 20.6<br>(178 / 21.4) | 176 / 20.7<br>(178 / 21.4) |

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
