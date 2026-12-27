# `mathri_sinhcf_*` and `mathri_sinhc_*`: `sinhc(x) = sinh(x)/x`

`sinh(x)/x`, with `1` at `±0`: at least 1 everywhere, `+∞` at `±∞`, NaN on NaN. It overflows binary32 later than
`sinh` does, from the word `0x42bbeaee` (`|x| = 0x1.77d5dcp6 ≈ 93.96`) on, where the result is `+∞`; the binary32 just
below gives at most `2^128·(1 - 2^-19)`, so that no result lies between the overflow threshold and `2^128`
(`Mathri.Special.Sinhc.ovf_lo32`, `ovf_hi32`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_sinhc_p0` | [-π/2, π/2] | 101 / 25.7<br>(101 / 25.7) | 184 / 185<br>(183 / 185) | 183 / 185<br>(183 / 185) | 183 / 185<br>(183 / 185) |
| | All (log-uniform) | 21.4 / 19.0<br>(21.8 / 19.4) | 105 / 104<br>(105 / 104) | 105 / 104<br>(105 / 104) | 106 / 103<br>(105 / 103) |
| `mathri_sinhc_p0_x2` | [-π/2, π/2] | 114 / 23.7<br>(113 / 23.7) | 199 / 100<br>(199 / 101) | 199 / 100<br>(199 / 101) | 199 / 101<br>(199 / 101) |
| | All (log-uniform) | 26.8 / 9.0<br>(26.6 / 9.0) | 111 / 55.2<br>(112 / 55.5) | 110 / 55.3<br>(111 / 55.2) | 110 / 55.2<br>(111 / 55.4) |
| `mathri_sinhc_p0_x4` | [-π/2, π/2] | 159 / 22.6<br>(159 / 22.8) | 253 / 61.9<br>(251 / 61.8) | 253 / 61.7<br>(251 / 61.9) | 253 / 61.8<br>(252 / 61.9) |
| | All (log-uniform) | 60.5 / 6.5<br>(60.6 / 6.6) | 148 / 33.6<br>(148 / 33.6) | 148 / 33.6<br>(148 / 33.6) | 148 / 33.9<br>(148 / 33.7) |
| `mathri_sinhc_p0_x8` | [-π/2, π/2] | 224 / 22.4<br>(224 / 22.4) | 331 / 41.1<br>(332 / 40.9) | 331 / 41.0<br>(330 / 41.1) | 332 / 41.1<br>(331 / 41.2) |
| | All (log-uniform) | 83.5 / 7.5<br>(83.3 / 7.5) | 186 / 22.3<br>(186 / 22.4) | 186 / 22.4<br>(186 / 22.6) | 186 / 22.4<br>(186 / 22.6) |
| `mathri_sinhcf_cr` | [-π/2, π/2] | 111 / 28.5<br>(111 / 28.7) | 237 / 240<br>(237 / 241) | 237 / 241<br>(237 / 242) | 240 / 243<br>(238 / 242) |
| | All (log-uniform) | 35.0 / 20.0<br>(35.0 / 19.9) | 147 / 146<br>(141 / 145) | 145 / 146<br>(141 / 144) | 149 / 147<br>(152 / 147) |
| `mathri_sinhcf_cr_x4` | [-π/2, π/2] | 159 / 25.7<br>(160 / 25.7) | 268 / 67.6<br>(268 / 67.4) | 269 / 67.6<br>(267 / 67.5) | 269 / 67.4<br>(269 / 67.4) |
| | All (log-uniform) | 68.7 / 10.2<br>(68.7 / 10.2) | 156 / 39.1<br>(156 / 39.1) | 156 / 39.0<br>(155 / 39.0) | 157 / 39.1<br>(157 / 39.0) |
| `mathri_sinhcf_cr_x8` | [-π/2, π/2] | 255 / 25.8<br>(255 / 25.6) | 375 / 46.2<br>(376 / 46.3) | 375 / 46.4<br>(377 / 46.2) | 386 / 47.7<br>(387 / 47.6) |
| | All (log-uniform) | 142 / 12.2<br>(142 / 12.3) | 246 / 29.4<br>(245 / 29.3) | 246 / 29.5<br>(247 / 29.4) | 257 / 30.9<br>(257 / 30.7) |
| `mathri_sinhcf_cr_x16` | [-π/2, π/2] | 450 / 26.6<br>(449 / 26.7) | 622 / 37.9<br>(612 / 37.5) | 626 / 37.9<br>(616 / 37.8) | 636 / 38.6<br>(627 / 38.5) |
| | All (log-uniform) | 291 / 16.9<br>(291 / 16.9) | 448 / 27.6<br>(446 / 27.3) | 450 / 27.6<br>(447 / 27.4) | 460 / 28.1<br>(459 / 27.8) |
| `mathri_sinhcf_p0` | [-π/2, π/2] | 68.1 / 11.1<br>(68.2 / 11.1) | 149 / 149<br>(150 / 148) | 148 / 149<br>(148 / 150) | 150 / 148<br>(150 / 148) |
| | All (log-uniform) | 22.1 / 17.6<br>(22.1 / 17.6) | 108 / 106<br>(108 / 106) | 108 / 106<br>(108 / 106) | 108 / 106<br>(108 / 106) |
| `mathri_sinhcf_p0_x4` | [-π/2, π/2] | 78.5 / 6.7<br>(78.4 / 6.7) | 162 / 41.4<br>(162 / 41.3) | 162 / 41.3<br>(162 / 41.3) | 162 / 41.3<br>(162 / 41.3) |
| | All (log-uniform) | 46.7 / 5.7<br>(47.1 / 5.7) | 128 / 32.2<br>(128 / 32.5) | 128 / 32.3<br>(128 / 32.2) | 128 / 32.3<br>(128 / 32.3) |
| `mathri_sinhcf_p0_x8` | [-π/2, π/2] | 107 / 6.6<br>(107 / 6.6) | 199 / 24.0<br>(198 / 23.6) | 200 / 23.5<br>(199 / 23.5) | 199 / 23.9<br>(198 / 23.6) |
| | All (log-uniform) | 89.1 / 6.2<br>(88.7 / 6.2) | 182 / 21.4<br>(182 / 21.3) | 182 / 21.4<br>(182 / 21.4) | 182 / 21.4<br>(182 / 21.4) |
| `mathri_sinhcf_p0_x16` | [-π/2, π/2] | 138 / 6.7<br>(138 / 6.7) | 250 / 14.8<br>(249 / 14.9) | 250 / 14.9<br>(250 / 14.9) | 251 / 14.8<br>(250 / 14.8) |
| | All (log-uniform) | 132 / 6.3<br>(132 / 6.4) | 239 / 14.2<br>(238 / 14.1) | 239 / 14.1<br>(238 / 14.2) | 239 / 14.1<br>(239 / 14.2) |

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
