# `mathri_sincpif_*` and `mathri_sincpi_*`: `sincpi(x) = sin(πx)/(πx)`

The normalized `sinc`. `±0` give `1`, every other integer a zero, `±∞` the limit `+0`, NaN gives NaN. The programs return
`+0` at the nonzero integers, but their theorems promise a zero of either sign.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_sinc` | [-π/2, π/2] | 65.9 / 17.9 | 65.9 / 17.8 | 65.9 / 17.8 | 65.9 / 17.8 |
| | All (log-uniform) | 31.1 / 19.7 | 30.9 / 19.5 | 30.7 / 19.5 | 31.1 / 19.4 |
| pxfm `f_sincpi` | [-π/2, π/2] | 63.4 / 14.3 | 65.8 / 16.9 | 65.9 / 17.0 | 65.8 / 16.9 |
| | All (log-uniform) | 21.7 / 18.2 | 21.7 / 18.2 | 21.7 / 18.2 | 21.7 / 18.3 |
| `mathri_sincpi_p0` | [-π/2, π/2] | 123 / 32.3<br>(123 / 32.2) | 203 / 205<br>(203 / 205) | 203 / 205<br>(203 / 205) | 203 / 205<br>(203 / 205) |
| | All (log-uniform) | 22.8 / 18.7<br>(22.8 / 18.7) | 109 / 108<br>(109 / 107) | 109 / 107<br>(109 / 108) | 109 / 108<br>(109 / 108) |
| `mathri_sincpi_p0_x2` | [-π/2, π/2] | 110 / 21.4<br>(110 / 21.4) | 197 / 101<br>(197 / 102) | 197 / 101<br>(197 / 102) | 197 / 101<br>(197 / 101) |
| | All (log-uniform) | 30.3 / 9.4<br>(30.2 / 9.3) | 114 / 57.4<br>(114 / 57.4) | 115 / 57.4<br>(114 / 57.4) | 115 / 57.4<br>(115 / 57.4) |
| `mathri_sincpi_p0_x4` | [-π/2, π/2] | 145 / 19.6<br>(145 / 19.6) | 238 / 57.9<br>(238 / 57.8) | 239 / 58.0<br>(236 / 57.8) | 238 / 57.4<br>(234 / 57.9) |
| | All (log-uniform) | 61.6 / 7.6<br>(61.5 / 7.6) | 156 / 35.4<br>(156 / 35.5) | 156 / 35.5<br>(156 / 35.5) | 156 / 35.5<br>(156 / 35.7) |
| `mathri_sincpi_p0_x8` | [-π/2, π/2] | 187 / 18.4<br>(187 / 18.4) | 288 / 34.9<br>(288 / 34.9) | 288 / 34.8<br>(288 / 34.9) | 287 / 34.8<br>(288 / 35.0) |
| | All (log-uniform) | 101 / 8.8<br>(101 / 8.8) | 196 / 23.5<br>(195 / 23.4) | 196 / 23.5<br>(196 / 23.5) | 196 / 23.5<br>(196 / 23.4) |
| GSL `gsl_sf_sinc` | [-π/2, π/2] | 72.0 / 20.4 | 71.9 / 20.4 | 72.0 / 20.3 | 72.1 / 20.4 |
| | All (log-uniform) | 48.8 / 31.3 | 49.0 / 31.2 | 49.0 / 31.2 | 48.8 / 31.3 |
| pxfm `f_sincpif` | [-π/2, π/2] | 51.7 / 7.0 | 51.7 / 7.0 | 51.7 / 7.0 | 51.7 / 7.0 |
| | All (log-uniform) | 27.7 / 19.4 | 27.8 / 19.4 | 27.8 / 19.4 | 27.7 / 19.4 |
| `mathri_sincpif_cr` | [-π/2, π/2] | 133 / 34.5<br>(132 / 34.4) | 248 / 250<br>(248 / 250) | 249 / 251<br>(249 / 250) | 256 / 258<br>(256 / 258) |
| | All (log-uniform) | 56.6 / 33.1<br>(56.3 / 33.1) | 163 / 164<br>(163 / 164) | 164 / 165<br>(164 / 164) | 166 / 167<br>(165 / 167) |
| `mathri_sincpif_cr_x4` | [-π/2, π/2] | 142 / 22.0<br>(142 / 22.0) | 243 / 61.8<br>(242 / 62.1) | 242 / 61.9<br>(243 / 61.9) | 243 / 61.8<br>(244 / 62.0) |
| | All (log-uniform) | 110 / 20.3<br>(110 / 20.2) | 227 / 57.8<br>(225 / 57.5) | 227 / 57.9<br>(227 / 57.7) | 228 / 57.9<br>(228 / 57.8) |
| `mathri_sincpif_cr_x8` | [-π/2, π/2] | 212 / 20.7<br>(211 / 20.7) | 333 / 40.8<br>(334 / 40.8) | 334 / 40.9<br>(335 / 41.0) | 343 / 42.1<br>(344 / 42.0) |
| | All (log-uniform) | 196 / 19.4<br>(196 / 19.4) | 337 / 41.1<br>(337 / 41.1) | 338 / 41.2<br>(338 / 41.3) | 347 / 42.2<br>(348 / 42.2) |
| `mathri_sincpif_cr_x16` | [-π/2, π/2] | 378 / 22.1<br>(377 / 22.2) | 552 / 33.6<br>(554 / 33.9) | 549 / 33.6<br>(555 / 33.9) | 563 / 34.2<br>(565 / 34.4) |
| | All (log-uniform) | 366 / 21.4<br>(365 / 21.4) | 583 / 35.6<br>(589 / 35.9) | 584 / 35.6<br>(586 / 35.8) | 601 / 36.7<br>(601 / 36.5) |
| `mathri_sincpif_p0` | [-π/2, π/2] | 101 / 21.3<br>(101 / 21.3) | 180 / 181<br>(180 / 181) | 180 / 181<br>(180 / 181) | 180 / 181<br>(180 / 181) |
| | All (log-uniform) | 51.1 / 30.7<br>(51.2 / 30.6) | 135 / 134<br>(135 / 134) | 136 / 134<br>(136 / 134) | 135 / 134<br>(135 / 134) |
| `mathri_sincpif_p0_x4` | [-π/2, π/2] | 118 / 17.6<br>(118 / 17.6) | 203 / 52.4<br>(204 / 52.4) | 204 / 52.3<br>(204 / 52.3) | 204 / 52.8<br>(204 / 52.4) |
| | All (log-uniform) | 106 / 18.1<br>(106 / 18.2) | 190 / 48.9<br>(190 / 48.9) | 191 / 48.9<br>(189 / 48.7) | 190 / 48.8<br>(189 / 48.7) |
| `mathri_sincpif_p0_x8` | [-π/2, π/2] | 175 / 16.4<br>(174 / 16.5) | 269 / 32.3<br>(270 / 32.4) | 269 / 32.5<br>(270 / 32.3) | 269 / 32.5<br>(270 / 32.3) |
| | All (log-uniform) | 172 / 16.7<br>(172 / 16.8) | 265 / 31.8<br>(267 / 31.8) | 265 / 31.9<br>(266 / 31.9) | 266 / 31.9<br>(265 / 31.8) |
| `mathri_sincpif_p0_x16` | [-π/2, π/2] | 327 / 18.9<br>(326 / 19.1) | 429 / 25.9<br>(427 / 26.1) | 429 / 26.1<br>(426 / 25.9) | 429 / 26.0<br>(427 / 26.1) |
| | All (log-uniform) | 319 / 18.6<br>(317 / 18.6) | 419 / 25.4<br>(418 / 25.5) | 421 / 25.5<br>(418 / 25.5) | 421 / 25.5<br>(417 / 25.5) |

## The binary32 program

`mathri_sincpif_p0` (`Mathri/Special/Sincpi/F32/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Special.Sincpi.F32.spfFn_spec`):

    |x| < 2^-16     1
    otherwise       round(sinpi(X)/(X·π)), X = x in binary64

* Below `2^-16`, `|sincpi x - 1| ≤ (πx)²/5 < 2^-30`.
* `sinpi(X)` is the body of the FMA-free `mathri_sinpi_p0` ([pi.md](pi.md)), called as a C function of its own,
  exact at the integers. The denominator is within `2^-43` relatively, the quotient within `2^-40`, and the one
  rounding to binary32 gives one of the two neighbours (`Mathri.F64.rnd_p0`), subnormal results included.

It has no FMA, so that both ladders run it.

## `mathri_sincpif_cr` and `mathri_sincpif_in`

As for `sinhcf` ([sinhc.md](sinhc.md)), both run the binary64 `mathri_sincpi_p0` below on the exact binary64 `x` and
round once (`Mathri/Special/Sincpi/F32/CR/Fn.lean`, `Mathri/Special/Sincpi/F32/IN/Fn.lean`): its result is within `2^-52`
relatively, and `tools/tmd_sinhcf.c` has decided with MPFR, for each of the 310,378,496 binary32 `x` from `2^-14` up to
below `2^23`, whether that rounds as `sin(πx)/(πx)` does. The axioms `Mathri.TMD.sincpif_tmd` and `sincpif_in_tmd`
(`Mathri/Special/Sincpi/F32/CR/TMD.lean`) state the outcome, with the exceptions listed.

* `_cr`: two inputs are listed, `|x| = 0x390d23e4` and `0x40419d08`, on which the program has been run in the kernel,
  for both signs. On the second the binary64 value is exactly between two binary32 numbers, just above the function;
  the program subtracts `2^-59` from it, on this word alone and without a branch. Below `2^-14` it returns `RN(1 - x²) = 1`; at a nonzero integer the binary64 value is a zero.
* `_in`: three inputs are listed, which the program keeps as exceptions; `[1⁻, 1]` below `2^-14`, two zeros at the nonzero integers. The directed modes of `_cr` take their
  results from its ends.

## The binary64 program

`mathri_sincpi_p0` (`Mathri/Special/Sincpi/F64/Fn.lean`) is within an ulp on every finite input, with no axiom and no FMA
(`Mathri.Special.Sincpi.F64.pdFn_spec`). With `a = |x|`:

    a < 2^-27       1
    a ≥ 2^52        +0, an integer
    otherwise       a = 2m + (K + t)/128, exact, |t| ≤ 1/2
                    t = 0 and 128 | K: +0, an integer
                    rh + rl ≈ t·π/128
                    h + l ≈ sin(Kπ/128 + rh + rl) = sin(πa)
                    ((h + l)·(1/π))/a, rounded once

* The reduction and `t·π/128` as a pair are those of the FMA-free `mathri_sinpi_p0` (`Mathri.Pi.ppRed`,
  `ppnDD`), the pair kernel that of the FMA-free `mathri_sin_cr` (`Mathri.NoFma.nfCRKP`), within `41·2^-64`
  relatively off the integers.
* The product by `1/π`, itself a pair of binary64, keeps the pair within `2^-57` (`Mathri.Special.Sincpi.ipPair_spec`).
* The quotient by `a` is that of `sinc` ([sinc.md](sinc.md), `Mathri.Special.Sinc.dqPair`): within `2^-55` relatively
  before its last addition rounds, half of what a result within an ulp allows.

There is no binary64 `_cr` or `_in`: they need a search of the hardest cases, which has not been made.

## Tests

`tests/ext_sincpi.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every
magnitude and at integers (`tools/check_ext.py`).
