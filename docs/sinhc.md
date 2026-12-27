# `mathri_sinhcf_*` and `mathri_sinhc_*`: `sinhc(x) = sinh(x)/x`

`sinh(x)/x`, with `1` at `±0`: at least 1 everywhere, `+∞` at `±∞`, NaN on NaN. It overflows binary32 later than
`sinh` does, from the word `0x42bbeaee` (`|x| = 0x1.77d5dcp6 ≈ 93.96`) on, where the result is `+∞`; the binary32 just
below gives at most `2^128·(1 - 2^-19)`, so that no result lies between the overflow threshold and `2^128`
(`Mathri.Special.Sinhc.ovf_lo32`, `ovf_hi32`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_sinhc_p0` | [-π/2, π/2] | 100 / 25.7<br>(100 / 25.7) | 183 / 185<br>(183 / 185) | 184 / 185<br>(184 / 185) | 183 / 185<br>(183 / 185) |
| | All (log-uniform) | 21.4 / 19.0<br>(21.3 / 19.0) | 105 / 104<br>(105 / 103) | 105 / 104<br>(105 / 104) | 105 / 103<br>(105 / 103) |
| `mathri_sinhc_p0_x2` | [-π/2, π/2] | 113 / 23.6<br>(113 / 23.6) | 199 / 101<br>(199 / 101) | 199 / 101<br>(199 / 101) | 199 / 101<br>(199 / 101) |
| | All (log-uniform) | 26.7 / 9.0<br>(26.7 / 9.0) | 111 / 55.5<br>(112 / 55.5) | 110 / 55.5<br>(111 / 55.7) | 112 / 55.7<br>(110 / 55.5) |
| `mathri_sinhc_p0_x4` | [-π/2, π/2] | 160 / 22.7<br>(160 / 22.7) | 251 / 61.8<br>(251 / 61.7) | 251 / 61.7<br>(252 / 61.9) | 251 / 61.6<br>(251 / 61.6) |
| | All (log-uniform) | 60.6 / 6.6<br>(60.9 / 6.6) | 148 / 33.6<br>(148 / 33.6) | 148 / 33.6<br>(148 / 33.6) | 148 / 33.6<br>(148 / 33.7) |
| `mathri_sinhc_p0_x8` | [-π/2, π/2] | 223 / 22.4<br>(224 / 22.3) | 331 / 40.9<br>(331 / 40.9) | 331 / 40.9<br>(332 / 41.0) | 332 / 41.0<br>(331 / 41.0) |
| | All (log-uniform) | 83.3 / 7.5<br>(83.4 / 7.5) | 186 / 22.5<br>(186 / 22.4) | 186 / 22.3<br>(186 / 22.3) | 186 / 22.4<br>(185 / 22.3) |
| `mathri_sinhcf_cr` | [-π/2, π/2] | 112 / 28.6<br>(111 / 28.9) | 237 / 241<br>(237 / 241) | 237 / 242<br>(238 / 239) | 238 / 244<br>(238 / 241) |
| | All (log-uniform) | 34.9 / 20.0<br>(35.0 / 19.9) | 152 / 145<br>(151 / 146) | 146 / 147<br>(146 / 146) | 150 / 147<br>(142 / 147) |
| `mathri_sinhcf_cr_x4` | [-π/2, π/2] | 159 / 25.6<br>(159 / 25.8) | 267 / 67.3<br>(268 / 67.3) | 267 / 67.4<br>(269 / 67.6) | 268 / 67.4<br>(268 / 67.4) |
| | All (log-uniform) | 69.0 / 10.1<br>(68.7 / 10.0) | 155 / 39.0<br>(155 / 38.9) | 155 / 38.9<br>(155 / 39.0) | 157 / 39.0<br>(156 / 39.0) |
| `mathri_sinhcf_cr_x8` | [-π/2, π/2] | 255 / 25.8<br>(255 / 25.7) | 376 / 46.4<br>(376 / 46.4) | 375 / 46.4<br>(376 / 46.4) | 386 / 47.5<br>(388 / 47.7) |
| | All (log-uniform) | 142 / 12.3<br>(142 / 12.3) | 245 / 29.2<br>(244 / 29.4) | 246 / 29.3<br>(245 / 29.4) | 256 / 30.7<br>(256 / 30.6) |
| `mathri_sinhcf_cr_x16` | [-π/2, π/2] | 449 / 26.7<br>(447 / 26.7) | 616 / 37.8<br>(618 / 38.0) | 618 / 37.8<br>(622 / 38.0) | 628 / 38.4<br>(633 / 38.3) |
| | All (log-uniform) | 293 / 17.0<br>(290 / 16.9) | 449 / 27.6<br>(449 / 27.5) | 451 / 27.5<br>(452 / 27.6) | 460 / 27.9<br>(459 / 28.0) |
| `mathri_sinhcf_p0` | [-π/2, π/2] | 68.2 / 11.1<br>(68.1 / 11.1) | 150 / 148<br>(150 / 148) | 150 / 148<br>(150 / 148) | 148 / 148<br>(150 / 148) |
| | All (log-uniform) | 22.1 / 17.7<br>(22.1 / 17.6) | 108 / 106<br>(108 / 106) | 108 / 106<br>(108 / 106) | 108 / 106<br>(108 / 106) |
| `mathri_sinhcf_p0_x4` | [-π/2, π/2] | 78.3 / 6.7<br>(78.3 / 6.7) | 162 / 41.3<br>(162 / 41.3) | 162 / 41.3<br>(160 / 41.5) | 162 / 41.3<br>(161 / 41.6) |
| | All (log-uniform) | 46.7 / 5.7<br>(47.0 / 5.7) | 129 / 32.2<br>(131 / 32.2) | 128 / 32.5<br>(131 / 32.2) | 128 / 32.2<br>(132 / 32.3) |
| `mathri_sinhcf_p0_x8` | [-π/2, π/2] | 107 / 6.6<br>(107 / 6.6) | 199 / 24.0<br>(199 / 24.0) | 200 / 23.9<br>(200 / 23.7) | 199 / 23.6<br>(200 / 23.7) |
| | All (log-uniform) | 88.7 / 6.2<br>(88.5 / 6.2) | 182 / 21.4<br>(182 / 21.2) | 182 / 21.3<br>(182 / 21.5) | 182 / 21.4<br>(182 / 21.7) |
| `mathri_sinhcf_p0_x16` | [-π/2, π/2] | 139 / 6.6<br>(138 / 6.7) | 253 / 14.9<br>(250 / 14.9) | 252 / 15.0<br>(250 / 14.9) | 253 / 15.0<br>(250 / 14.9) |
| | All (log-uniform) | 132 / 6.4<br>(132 / 6.4) | 241 / 14.3<br>(239 / 14.2) | 241 / 14.3<br>(239 / 14.2) | 241 / 14.3<br>(239 / 14.1) |

## The binary32 program

`mathri_sinhcf_p0` (`Mathri/Special/Sinhc/F32/Fn.lean`) is within an ulp on every finite input whose result is finite, with
no axiom (`Mathri.Special.Sinhc.F32.shcFn_spec`):

    |x| < 2^-14                 1
    |x| ≥ 0x1.77d5dcp6          +∞
    otherwise                   h = |x|/2, exact
                                round(sinh(h)·cosh(h)/h), in binary64

* Below `2^-14`, `|sinhc x - 1| ≤ x²/5 < 2^-30` (`Mathri.Special.Sinhc.sinhc_small`).
* `sinh h` and `cosh h` are the kernels of the FMA-free `mathri_sinhf_p0` ([sinhf.md](sinhf.md)), within `2^-28` and
  `2^-29` relatively, from one reduction and one evaluation of their polynomials. They are proved up to
  `|x| ≈ 89.4`, where `sinhf` overflows; halving the argument reaches past `93.96`.
* The quotient is within `2^-26` relatively before the one rounding to binary32, which gives one of the two
  neighbours.

It has no FMA, so that both ladders run it.

## `mathri_sinhcf_cr` and `mathri_sinhcf_in`

Both run the binary64 `mathri_sinhc_p0` below on the exact binary64 `x` and round once
(`Mathri/Special/Sinhc/F32/CR/Fn.lean`, `Mathri/Special/Sinhc/F32/IN/Fn.lean`). Its result is within `2^-52` relatively, so that it
rounds as `sinh(x)/x` does unless that lies this close to a rounding boundary. `tools/tmd_sinhcf.c` has decided with
MPFR, for each of the 171,698,926 binary32 `x` from `2^-14` to the overflow threshold, whether it does: the axioms
`Mathri.TMD.sinhcf_tmd` and `sinhcf_in_tmd` (`Mathri/Special/Sinhc/F32/CR/TMD.lean`) state the outcome, with the exceptions
listed.

* `_cr`: one input is listed, `|x| = 0x3d97540a`. There the binary64 value is exactly between two binary32 numbers,
  just above `sinh(x)/x`; the program subtracts `2^-52` from it, on this word alone and without a branch. It has been
  run in the kernel on this input, for both signs. Below `2^-14` it returns `RN(1 + x²) = 1`.
* `_in`: two inputs are listed, which the program keeps as exceptions; `[1, 1⁺]` below `2^-12`, `[largest finite, +∞]` from the overflow
  threshold on. The directed modes of `_cr` take their results from its ends.

## The binary64 program

`mathri_sinhc_p0` (`Mathri/Special/Sinhc/F64/P0/Fn.lean`) is within an ulp on every finite input whose result is finite, with
no axiom and no FMA (`Mathri.Special.Sinhc.F64.P0.Gen.certified`). With `a = |x|`:

    a < 2^-26                       1
    a < 1/8                         1 + a²·(1/6 + a²·(1/120 + a²·(1/5040 + a²/362880)))
    a < 26                          (s + l)/a, rounded once, s + l ≈ sinh a
    a < 0x1.668687662925cp9         2^k·((hi + t)/a), hi + t ≈ sinh(a)/2^k
    otherwise                       +∞, from ≈ 717.05 on

* Below `1/8` Taylor's remainder is under `2^-55`, and the sum that is rounded last is at least 1.
* From there on, `s + l` and `hi + t` are the middle and big paths of the FMA-free `mathri_sinh_p0` before their last
  addition: `(e^a - e^-a)/2` from two runs of the kernel of `exp`, and `(e^(a/2))²/2^(k+1)` with Dekker's square. They
  are within `9·2^-59` relatively (`e^-a` is below `2^-74` of `e^a` on the big path).
* `Mathri.Special.Sinc.dqPair`, which `sinc` runs too, divides the pair by `a`: within `2^-55` relatively before its one rounding
  (`dqPair_wide`), so that the result is one of the two neighbours. The big path then scales through the exponent
  field, exactly.
* The binary64 just below the threshold gives at most `2^1024·(1 - 2^-44)`, the next one `2^1024` or more
  (`Mathri.Special.Sinhc.ovf_lo64`, `ovf_hi64`).

## Tests

`tests/ext_sinhc.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every
magnitude, more of them around the overflow threshold (`tools/check_ext.py`).
