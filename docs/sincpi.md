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
| `mathri_sincpi_p0` | [-π/2, π/2] | 123 / 32.3<br>(123 / 32.1) | 200 / 206<br>(202 / 206) | 201 / 205<br>(202 / 205) | 200 / 204<br>(200 / 204) |
| | All (log-uniform) | 22.8 / 18.7<br>(22.8 / 18.7) | 109 / 107<br>(109 / 107) | 109 / 108<br>(109 / 107) | 109 / 108<br>(109 / 107) |
| `mathri_sincpi_p0_x2` | [-π/2, π/2] | 108 / 20.1<br>(108 / 20.1) | 191 / 99.1<br>(191 / 99.0) | 191 / 99.1<br>(191 / 98.8) | 191 / 99.1<br>(191 / 99.0) |
| | All (log-uniform) | 30.2 / 9.5<br>(30.3 / 9.1) | 114 / 57.5<br>(114 / 57.5) | 114 / 57.5<br>(115 / 57.3) | 115 / 57.4<br>(114 / 57.5) |
| `mathri_sincpi_p0_x4` | [-π/2, π/2] | 143 / 19.4<br>(143 / 19.3) | 237 / 57.7<br>(237 / 57.5) | 237 / 57.5<br>(237 / 57.6) | 237 / 57.8<br>(236 / 57.6) |
| | All (log-uniform) | 61.2 / 7.7<br>(61.5 / 7.7) | 156 / 35.6<br>(156 / 35.3) | 156 / 35.3<br>(156 / 35.5) | 156 / 35.6<br>(156 / 35.3) |
| `mathri_sincpi_p0_x8` | [-π/2, π/2] | 180 / 17.4<br>(180 / 17.3) | 278 / 33.8<br>(278 / 33.6) | 278 / 33.7<br>(278 / 33.8) | 278 / 33.8<br>(277 / 33.7) |
| | All (log-uniform) | 98.5 / 8.3<br>(98.5 / 8.3) | 188 / 22.5<br>(188 / 22.4) | 188 / 22.5<br>(189 / 22.6) | 188 / 22.5<br>(188 / 22.5) |
| GSL `gsl_sf_sinc` | [-π/2, π/2] | 72.0 / 20.4 | 71.9 / 20.4 | 72.0 / 20.3 | 72.1 / 20.4 |
| | All (log-uniform) | 48.8 / 31.3 | 49.0 / 31.2 | 49.0 / 31.2 | 48.8 / 31.3 |
| pxfm `f_sincpif` | [-π/2, π/2] | 51.7 / 7.0 | 51.7 / 7.0 | 51.7 / 7.0 | 51.7 / 7.0 |
| | All (log-uniform) | 27.7 / 19.4 | 27.8 / 19.4 | 27.8 / 19.4 | 27.7 / 19.4 |
| `mathri_sincpif_cr` | [-π/2, π/2] | 133 / 34.5<br>(134 / 34.4) | 249 / 252<br>(249 / 252) | 250 / 253<br>(250 / 251) | 257 / 260<br>(257 / 260) |
| | All (log-uniform) | 56.8 / 33.6<br>(56.6 / 33.6) | 164 / 164<br>(163 / 163) | 164 / 164<br>(164 / 164) | 165 / 167<br>(165 / 166) |
| `mathri_sincpif_cr_x4` | [-π/2, π/2] | 141 / 21.2<br>(141 / 21.2) | 240 / 61.2<br>(241 / 61.2) | 240 / 61.2<br>(240 / 61.1) | 242 / 60.9<br>(242 / 60.9) |
| | All (log-uniform) | 109 / 19.8<br>(109 / 19.9) | 226 / 57.7<br>(226 / 57.6) | 226 / 57.7<br>(227 / 57.8) | 228 / 57.7<br>(226 / 57.6) |
| `mathri_sincpif_cr_x8` | [-π/2, π/2] | 204 / 19.7<br>(204 / 19.6) | 329 / 40.2<br>(330 / 40.2) | 330 / 40.2<br>(331 / 40.3) | 339 / 41.5<br>(338 / 41.4) |
| | All (log-uniform) | 187 / 18.4<br>(187 / 18.4) | 330 / 40.2<br>(331 / 40.2) | 330 / 40.2<br>(331 / 40.4) | 341 / 41.4<br>(340 / 41.6) |
| `mathri_sincpif_cr_x16` | [-π/2, π/2] | 353 / 20.3<br>(352 / 20.3) | 514 / 31.6<br>(512 / 31.4) | 515 / 31.4<br>(515 / 31.4) | 525 / 32.0<br>(527 / 32.1) |
| | All (log-uniform) | 340 / 19.6<br>(339 / 19.7) | 550 / 33.9<br>(552 / 33.9) | 553 / 33.9<br>(553 / 33.8) | 566 / 34.6<br>(564 / 34.6) |
| `mathri_sincpif_p0` | [-π/2, π/2] | 102 / 21.0<br>(102 / 21.0) | 95.1 / 12.5<br>(95.0 / 12.6) | 95.1 / 12.5<br>(95.1 / 12.6) | 95.1 / 12.5<br>(95.1 / 12.6) |
| | All (log-uniform) | 51.9 / 30.4<br>(51.8 / 30.3) | 30.6 / 20.4<br>(30.9 / 20.6) | 30.5 / 20.4<br>(30.8 / 20.6) | 30.5 / 20.4<br>(30.8 / 20.6) |
| `mathri_sincpif_p0_x4` | [-π/2, π/2] | 116 / 16.8<br>(115 / 16.8) | 102 / 11.0<br>(102 / 11.1) | 102 / 11.0<br>(102 / 11.1) | 102 / 11.1<br>(102 / 11.1) |
| | All (log-uniform) | 105 / 17.7<br>(104 / 17.7) | 78.5 / 11.0<br>(78.6 / 11.0) | 78.1 / 11.0<br>(78.2 / 11.0) | 78.3 / 11.0<br>(78.6 / 11.0) |
| `mathri_sincpif_p0_x8` | [-π/2, π/2] | 167 / 15.4<br>(168 / 15.4) | 158 / 10.9<br>(159 / 10.9) | 157 / 10.9<br>(159 / 10.8) | 158 / 10.9<br>(159 / 10.9) |
| | All (log-uniform) | 164 / 15.5<br>(164 / 15.4) | 141 / 10.8<br>(141 / 10.9) | 140 / 10.8<br>(140 / 10.9) | 141 / 10.8<br>(141 / 10.8) |
| `mathri_sincpif_p0_x16` | [-π/2, π/2] | 285 / 15.9<br>(288 / 16.0) | 191 / 10.4<br>(191 / 10.4) | 191 / 10.4<br>(191 / 10.4) | 191 / 10.4<br>(191 / 10.4) |
| | All (log-uniform) | 283 / 15.8<br>(283 / 15.8) | 200 / 10.9<br>(200 / 10.9) | 200 / 10.9<br>(200 / 10.9) | 199 / 10.9<br>(200 / 10.9) |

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
