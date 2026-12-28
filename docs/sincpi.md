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
| `mathri_sincpi_p0` | [-π/2, π/2] | 123 / 32.3<br>(123 / 32.1) | 203 / 205<br>(203 / 205) | 204 / 205<br>(203 / 205) | 203 / 205<br>(203 / 206) |
| | All (log-uniform) | 22.8 / 18.7<br>(22.9 / 18.7) | 110 / 108<br>(109 / 108) | 110 / 108<br>(109 / 107) | 110 / 108<br>(109 / 107) |
| `mathri_sincpi_p0_x2` | [-π/2, π/2] | 110 / 21.4<br>(110 / 21.4) | 197 / 101<br>(197 / 101) | 197 / 101<br>(197 / 101) | 197 / 102<br>(196 / 101) |
| | All (log-uniform) | 30.3 / 9.3<br>(30.3 / 9.2) | 114 / 57.4<br>(114 / 57.4) | 114 / 57.5<br>(114 / 57.4) | 114 / 57.4<br>(114 / 57.4) |
| `mathri_sincpi_p0_x4` | [-π/2, π/2] | 146 / 19.6<br>(145 / 19.6) | 238 / 57.7<br>(238 / 57.9) | 236 / 57.8<br>(238 / 57.9) | 239 / 57.7<br>(238 / 57.9) |
| | All (log-uniform) | 61.8 / 7.6<br>(61.7 / 7.6) | 156 / 35.5<br>(156 / 35.6) | 156 / 35.4<br>(156 / 35.6) | 156 / 35.7<br>(156 / 35.4) |
| `mathri_sincpi_p0_x8` | [-π/2, π/2] | 188 / 18.4<br>(187 / 18.4) | 289 / 34.9<br>(288 / 34.8) | 287 / 34.8<br>(287 / 34.8) | 289 / 34.9<br>(288 / 34.9) |
| | All (log-uniform) | 101 / 8.8<br>(101 / 8.8) | 196 / 23.5<br>(196 / 23.5) | 196 / 23.4<br>(196 / 23.5) | 196 / 23.5<br>(196 / 23.5) |
| GSL `gsl_sf_sinc` | [-π/2, π/2] | 72.0 / 20.4 | 71.9 / 20.4 | 72.0 / 20.3 | 72.1 / 20.4 |
| | All (log-uniform) | 48.8 / 31.3 | 49.0 / 31.2 | 49.0 / 31.2 | 48.8 / 31.3 |
| pxfm `f_sincpif` | [-π/2, π/2] | 51.7 / 7.0 | 51.7 / 7.0 | 51.7 / 7.0 | 51.7 / 7.0 |
| | All (log-uniform) | 27.7 / 19.4 | 27.8 / 19.4 | 27.8 / 19.4 | 27.7 / 19.4 |
| `mathri_sincpif_cr` | [-π/2, π/2] | 132 / 34.4<br>(133 / 34.3) | 248 / 250<br>(248 / 250) | 249 / 251<br>(249 / 250) | 256 / 258<br>(256 / 258) |
| | All (log-uniform) | 56.2 / 33.3<br>(56.5 / 33.2) | 164 / 164<br>(163 / 163) | 164 / 164<br>(164 / 164) | 165 / 166<br>(165 / 167) |
| `mathri_sincpif_cr_x4` | [-π/2, π/2] | 142 / 22.0<br>(142 / 22.0) | 243 / 61.9<br>(242 / 61.9) | 243 / 61.8<br>(243 / 62.0) | 244 / 61.9<br>(244 / 61.8) |
| | All (log-uniform) | 111 / 20.3<br>(111 / 20.4) | 227 / 57.8<br>(226 / 57.7) | 227 / 57.9<br>(227 / 57.9) | 228 / 57.9<br>(228 / 57.8) |
| `mathri_sincpif_cr_x8` | [-π/2, π/2] | 211 / 20.7<br>(211 / 20.6) | 334 / 40.8<br>(334 / 40.8) | 335 / 40.9<br>(335 / 41.0) | 343 / 42.2<br>(344 / 42.2) |
| | All (log-uniform) | 196 / 19.6<br>(196 / 19.5) | 338 / 41.2<br>(337 / 41.2) | 338 / 41.2<br>(339 / 41.3) | 347 / 42.3<br>(348 / 42.3) |
| `mathri_sincpif_cr_x16` | [-π/2, π/2] | 379 / 22.1<br>(375 / 22.0) | 553 / 33.7<br>(550 / 33.6) | 552 / 33.6<br>(550 / 33.5) | 560 / 34.2<br>(560 / 34.1) |
| | All (log-uniform) | 366 / 21.7<br>(360 / 21.2) | 584 / 35.5<br>(582 / 35.6) | 592 / 35.8<br>(586 / 35.5) | 602 / 36.3<br>(597 / 36.2) |
| `mathri_sincpif_p0` | [-π/2, π/2] | 101 / 21.3<br>(101 / 21.3) | 94.2 / 12.2<br>(94.2 / 12.2) | 94.2 / 12.2<br>(94.2 / 12.2) | 94.2 / 12.2<br>(94.2 / 12.2) |
| | All (log-uniform) | 51.1 / 30.6<br>(51.4 / 30.5) | 30.5 / 20.4<br>(31.1 / 20.6) | 30.6 / 20.4<br>(30.8 / 20.4) | 30.6 / 20.3<br>(31.1 / 20.6) |
| `mathri_sincpif_p0_x4` | [-π/2, π/2] | 118 / 17.6<br>(118 / 17.6) | 103 / 10.9<br>(103 / 10.9) | 103 / 10.9<br>(103 / 10.9) | 103 / 10.9<br>(103 / 10.9) |
| | All (log-uniform) | 106 / 18.2<br>(106 / 18.1) | 79.0 / 10.9<br>(79.1 / 11.0) | 78.8 / 10.9<br>(78.9 / 10.9) | 78.9 / 10.9<br>(79.0 / 11.0) |
| `mathri_sincpif_p0_x8` | [-π/2, π/2] | 175 / 16.3<br>(174 / 16.4) | 159 / 10.8<br>(159 / 10.8) | 158 / 10.8<br>(159 / 10.8) | 158 / 10.8<br>(159 / 10.8) |
| | All (log-uniform) | 173 / 16.6<br>(173 / 16.4) | 141 / 10.7<br>(141 / 10.7) | 141 / 10.7<br>(141 / 10.6) | 141 / 10.7<br>(141 / 10.7) |
| `mathri_sincpif_p0_x16` | [-π/2, π/2] | 324 / 19.0<br>(322 / 18.9) | 189 / 10.1<br>(189 / 10.1) | 189 / 10.1<br>(189 / 10.1) | 189 / 10.0<br>(189 / 10.1) |
| | All (log-uniform) | 316 / 18.6<br>(316 / 18.6) | 197 / 10.6<br>(197 / 10.7) | 197 / 10.6<br>(198 / 10.6) | 197 / 10.6<br>(198 / 10.6) |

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

Outside round-to-nearest, `mathri_sincpif_p0` runs `mathri_sincpif_p0_any`: the sine in binary64 in the caller's mode, from the FMA-free kernel of `mathri_sinpif_p0`, divided by `πx` and rounded to nearest on its words, within an ulp in every mode with no axiom ([`Any.lean`](../Mathri/Special/Sincpi/F32/P0/Any.lean)).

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
