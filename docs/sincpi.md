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
| `mathri_sincpi_p0` | [-π/2, π/2] | 123 / 32.4<br>(123 / 32.4) | 200 / 207<br>(200 / 207) | 200 / 207<br>(200 / 207) | 200 / 207<br>(200 / 207) |
| | All (log-uniform) | 22.7 / 18.7<br>(22.8 / 18.7) | 109 / 107<br>(109 / 107) | 109 / 107<br>(109 / 108) | 109 / 107<br>(109 / 108) |
| `mathri_sincpi_p0_x2` | [-π/2, π/2] | 108 / 20.2<br>(108 / 20.1) | 195 / 99.0<br>(195 / 99.3) | 194 / 99.1<br>(195 / 99.2) | 191 / 99.2<br>(195 / 98.6) |
| | All (log-uniform) | 30.4 / 9.2<br>(30.5 / 9.2) | 115 / 57.7<br>(115 / 57.8) | 115 / 57.9<br>(115 / 57.7) | 115 / 57.6<br>(115 / 57.8) |
| `mathri_sincpi_p0_x4` | [-π/2, π/2] | 142 / 19.1<br>(144 / 18.8) | 234 / 56.5<br>(232 / 57.3) | 234 / 56.4<br>(233 / 57.2) | 234 / 56.4<br>(232 / 57.4) |
| | All (log-uniform) | 61.0 / 7.6<br>(61.0 / 7.5) | 157 / 36.3<br>(156 / 35.8) | 157 / 36.2<br>(156 / 35.9) | 157 / 36.1<br>(156 / 35.9) |
| `mathri_sincpi_p0_x8` | [-π/2, π/2] | 182 / 16.9<br>(181 / 16.9) | 281 / 34.5<br>(273 / 33.5) | 277 / 34.5<br>(273 / 33.4) | 276 / 34.4<br>(275 / 33.5) |
| | All (log-uniform) | 92.2 / 7.9<br>(92.0 / 8.0) | 190 / 22.7<br>(189 / 22.5) | 189 / 22.6<br>(189 / 22.5) | 189 / 22.6<br>(189 / 22.5) |
| GSL `gsl_sf_sinc` | [-π/2, π/2] | 72.0 / 20.4 | 71.9 / 20.4 | 72.0 / 20.3 | 72.1 / 20.4 |
| | All (log-uniform) | 48.8 / 31.3 | 49.0 / 31.2 | 49.0 / 31.2 | 48.8 / 31.3 |
| pxfm `f_sincpif` | [-π/2, π/2] | 51.7 / 7.0 | 51.7 / 7.0 | 51.7 / 7.0 | 51.7 / 7.0 |
| | All (log-uniform) | 27.7 / 19.4 | 27.8 / 19.4 | 27.8 / 19.4 | 27.7 / 19.4 |
| `mathri_sincpif_cr` | [-π/2, π/2] | 132 / 34.6<br>(132 / 34.6) | 250 / 252<br>(251 / 254) | 251 / 253<br>(251 / 253) | 257 / 260<br>(257 / 260) |
| | All (log-uniform) | 56.3 / 32.0<br>(56.4 / 32.0) | 164 / 164<br>(164 / 164) | 164 / 165<br>(164 / 165) | 165 / 167<br>(165 / 167) |
| `mathri_sincpif_cr_x4` | [-π/2, π/2] | 136 / 20.6<br>(136 / 20.6) | 242 / 62.3<br>(242 / 62.3) | 242 / 62.2<br>(242 / 62.3) | 243 / 62.2<br>(243 / 62.3) |
| | All (log-uniform) | 108 / 19.5<br>(109 / 19.4) | 226 / 57.9<br>(225 / 57.9) | 225 / 57.8<br>(226 / 57.9) | 226 / 58.0<br>(227 / 57.9) |
| `mathri_sincpif_cr_x8` | [-π/2, π/2] | 206 / 19.5<br>(208 / 18.9) | 328 / 40.1<br>(331 / 40.3) | 329 / 40.3<br>(334 / 40.7) | 337 / 41.3<br>(341 / 41.6) |
| | All (log-uniform) | 188 / 18.2<br>(190 / 17.6) | 325 / 39.8<br>(331 / 40.2) | 325 / 39.8<br>(340 / 41.5) | 334 / 40.6<br>(339 / 41.2) |
| `mathri_sincpif_cr_x16` | [-π/2, π/2] | 345 / 19.4<br>(345 / 19.4) | 504 / 30.8<br>(504 / 30.8) | 505 / 30.8<br>(505 / 30.9) | 518 / 31.4<br>(518 / 31.4) |
| | All (log-uniform) | 333 / 18.8<br>(333 / 18.8) | 535 / 33.0<br>(536 / 32.9) | 540 / 33.0<br>(540 / 32.9) | 550 / 33.5<br>(550 / 33.6) |
| `mathri_sincpif_p0` | [-π/2, π/2] | 102 / 21.2<br>(102 / 21.2) | 95.1 / 12.7<br>(95.1 / 12.7) | 95.1 / 12.7<br>(95.1 / 12.7) | 95.1 / 12.7<br>(95.1 / 12.7) |
| | All (log-uniform) | 51.2 / 30.2<br>(51.2 / 30.4) | 30.3 / 20.0<br>(30.4 / 20.2) | 30.3 / 20.1<br>(30.3 / 20.1) | 30.3 / 20.1<br>(30.4 / 20.2) |
| `mathri_sincpif_p0_x4` | [-π/2, π/2] | 114 / 16.3<br>(115 / 16.3) | 102 / 10.6<br>(102 / 10.5) | 102 / 10.6<br>(102 / 10.6) | 102 / 10.6<br>(102 / 10.6) |
| | All (log-uniform) | 105 / 16.9<br>(104 / 16.9) | 78.4 / 10.8<br>(78.1 / 10.6) | 78.2 / 10.8<br>(77.9 / 10.6) | 78.6 / 10.8<br>(78.3 / 10.7) |
| `mathri_sincpif_p0_x8` | [-π/2, π/2] | 167 / 14.7<br>(167 / 14.5) | 146 / 9.4<br>(146 / 9.4) | 146 / 9.4<br>(146 / 9.5) | 146 / 9.4<br>(146 / 9.4) |
| | All (log-uniform) | 163 / 14.4<br>(163 / 14.3) | 139 / 9.7<br>(139 / 9.7) | 139 / 9.7<br>(139 / 9.6) | 139 / 9.7<br>(139 / 9.6) |
| `mathri_sincpif_p0_x16` | [-π/2, π/2] | 274 / 15.6<br>(274 / 15.7) | 182 / 8.7<br>(179 / 8.7) | 182 / 8.7<br>(180 / 8.7) | 181 / 8.6<br>(179 / 8.6) |
| | All (log-uniform) | 268 / 15.3<br>(269 / 15.3) | 190 / 9.4<br>(190 / 9.2) | 190 / 9.4<br>(189 / 9.2) | 191 / 9.3<br>(190 / 9.2) |

## The binary32 program

`mathri_sincpif_p0` (`Mathri/Special/Sincpi/F32/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Special.Sincpi.F32.spfFn_spec`):

    |x| < 2^-16     1
    otherwise       round(sinpi(X)/(X·π)), X = x in binary64

* Below `2^-16`, `|sincpi x - 1| ≤ (πx)²/5 < 2^-30`.
* `sinpi(X)` is the body of `mathri_sinpi_p0` ([pi.md](pi.md)), called as a C function of its own,
  exact at the integers. The denominator is within `2^-43` relatively, the quotient within `2^-40`, and the one
  rounding to binary32 gives one of the two neighbours (`Mathri.F64.rnd_p0`), subnormal results included.

The FMA ladder takes that body with FMA, the FMA-free one that without.

Outside round-to-nearest, `mathri_sincpif_p0` runs `mathri_sincpif_p0_any`: the sine in binary64 in the caller's mode, from the FMA-free kernel of `mathri_sinpif_p0`, divided by `πx` and rounded to nearest on its words, within an ulp in every mode with no axiom ([`Any.lean`](../Mathri/Special/Sincpi/F32/P0/Any.lean)).

## `mathri_sincpif_cr` and `mathri_sincpif_in`

With FMA they evaluate the sine by the row kernel of `mathri_sinpif_p0` and `_cr` ([pif.md](pif.md)) on `a = |x|`
(`Mathri/Special/Sincpi/F32/CR/Row.lean`, `Mathri/Special/Sincpi/F32/IN/Row.lean`):

    0 < a < 2^16      kf = a + 1.5·2^17, r = a - (kf - 1.5·2^17), j = bits(kf) mod 128    (binary32)
                      round(ksin(j, r)/(a·π))                                             (binary64)
    2^23 ≤ a ≤ ∞      +0: an integer, or the limit
    otherwise         a cold call of the FMA-free program below

The kernel is within `25·2^-54` of `sin(πa)` relatively, so the quotient is within `2^-49` of `sin(πx)/(πx)`
(`Mathri.Special.Sincpi.F32.CR.quot_close`). `tools/tmd_sinhcf.c` has decided with MPFR, for each of the
310,378,496 binary32 `x` from `2^-14` up to below `2^23`, whether every value that close rounds as
`sin(πx)/(πx)` does. The axioms `Mathri.TMD.sincpif_tmd` and `sincpif_in_tmd`
(`Mathri/Special/Sincpi/F32/CR/TMD.lean`) state the outcome, with the exceptions listed. Below `2^-14` the
quotient of `_cr` rounds to 1, and at a nonzero integer it is `+0`; `_in` takes the cold call below `2^-14`.

Without FMA both run the binary64 `mathri_sincpi_p0` below on the exact binary64 `x` and round once
(`Mathri/Special/Sincpi/F32/CR/Fn.lean`, `Mathri/Special/Sincpi/F32/IN/Fn.lean`), as for `sinhcf`
([sinhc.md](sinhc.md)): its result is within `2^-52` relatively, inside the margin of the same axioms.

* `_cr`: the listed inputs have been run in the kernel. The FMA-free program subtracts `2^-59` from the binary64 value
  on the word `0x40419d08` alone, without a branch: there the value is exactly between two binary32 numbers, just
  above the function.
* `_in`: the listed inputs are kept as exceptions; `[1⁻, 1]` below `2^-14`, two zeros at the nonzero integers. The
  directed modes of `_cr` take their results from its ends.

## The binary64 program

`mathri_sincpi_p0` (`Mathri/Special/Sincpi/F64/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Special.Sincpi.F64.pdFn_spec`). With FMA and without it, the program is the same but for the reduced argument,
the pair kernel and the exact products (`Mathri.F64.FmaChoice`); the binary32 programs below that run it without FMA
run the FMA-free one. With `a = |x|`:

    a < 2^-27       1
    a ≥ 2^52        +0, an integer
    otherwise       a = 2m + (K + t)/128, exact, |t| ≤ 1/2
                    t = 0 and 128 | K: +0, an integer
                    rh + rl ≈ t·π/128
                    h + l ≈ sin(Kπ/128 + rh + rl) = sin(πa)
                    ((h + l)·(1/π))/a, rounded once

* The reduction is that of `mathri_sinpi_p0` (`Mathri.Pi.ppRed`). With FMA, `t·π/128` as a pair is that of
  `mathri_sinpi_p0` (`Mathri.Pi.ppRH`, `ppRL`) and the pair kernel that of the first stage of `mathri_sin_cr`
  (`Mathri.Sin.qkKer`); without, they are those of the FMA-free programs (`Mathri.Pi.ppnDD`, `Mathri.NoFma.nfCRKP`).
  The pair is within `41·2^-64` relatively off the integers.
* The product by `1/π`, itself a pair of binary64, keeps the pair within `2^-57` (`Mathri.Special.Sincpi.ipPair_spec`).
* The quotient by `a` is that of `sinc` ([sinc.md](sinc.md), `Mathri.Special.Sinc.dqPair`): within `2^-55` relatively
  before its last addition rounds, half of what a result within an ulp allows.

There is no binary64 `_cr` or `_in`: they need a search of the hardest cases, which has not been made.

## Tests

`tests/ext_sincpi.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every
magnitude and at integers (`tools/check_ext.py`).
