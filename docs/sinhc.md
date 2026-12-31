# `mathri_sinhcf_*` and `mathri_sinhc_*`: `sinhc(x) = sinh(x)/x`

`sinh(x)/x`, with `1` at `±0`: at least 1 everywhere, `+∞` at `±∞`, NaN on NaN. It overflows binary32 later than
`sinh` does, from the word `0x42bbeaee` (`|x| = 0x1.77d5dcp6 ≈ 93.96`) on, where the result is `+∞`; the binary32 just
below gives at most `2^128·(1 - 2^-19)`, so that no result lies between the overflow threshold and `2^128`
(`Mathri.Special.Sinhc.ovf_lo32`, `ovf_hi32`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_sinhc_p0` | [-π/2, π/2] | 100 / 25.7<br>(100 / 25.7) | 184 / 186<br>(184 / 186) | 184 / 186<br>(183 / 186) | 184 / 186<br>(184 / 186) |
| | All (log-uniform) | 21.2 / 19.0<br>(21.3 / 19.0) | 105 / 104<br>(105 / 104) | 105 / 104<br>(105 / 104) | 105 / 104<br>(105 / 104) |
| `mathri_sinhc_p0_x2` | [-π/2, π/2] | 114 / 23.8<br>(113 / 23.7) | 199 / 102<br>(198 / 102) | 199 / 102<br>(198 / 102) | 197 / 102<br>(198 / 102) |
| | All (log-uniform) | 26.7 / 9.0<br>(26.9 / 9.1) | 112 / 56.2<br>(112 / 56.2) | 112 / 56.2<br>(112 / 56.2) | 110 / 55.2<br>(112 / 56.2) |
| `mathri_sinhc_p0_x4` | [-π/2, π/2] | 159 / 22.6<br>(159 / 22.6) | 251 / 61.1<br>(251 / 61.2) | 250 / 61.1<br>(251 / 61.2) | 250 / 61.2<br>(251 / 61.2) |
| | All (log-uniform) | 58.1 / 6.4<br>(58.0 / 6.4) | 147 / 33.5<br>(147 / 33.5) | 147 / 33.5<br>(147 / 33.5) | 147 / 33.5<br>(147 / 33.5) |
| `mathri_sinhc_p0_x8` | [-π/2, π/2] | 223 / 22.2<br>(223 / 22.1) | 321 / 39.5<br>(324 / 39.5) | 322 / 39.5<br>(323 / 39.5) | 321 / 39.6<br>(324 / 39.6) |
| | All (log-uniform) | 73.6 / 6.5<br>(73.6 / 6.5) | 170 / 20.1<br>(170 / 20.1) | 170 / 20.0<br>(170 / 20.0) | 170 / 20.2<br>(170 / 20.1) |
| `mathri_sinhcf_cr` | [-π/2, π/2] | 111 / 28.5<br>(112 / 28.7) | 237 / 239<br>(238 / 241) | 238 / 241<br>(239 / 244) | 238 / 242<br>(240 / 247) |
| | All (log-uniform) | 34.9 / 19.2<br>(35.0 / 19.2) | 140 / 145<br>(141 / 145) | 142 / 144<br>(143 / 145) | 149 / 148<br>(149 / 148) |
| `mathri_sinhcf_cr_x4` | [-π/2, π/2] | 159 / 25.5<br>(158 / 25.5) | 267 / 67.7<br>(266 / 67.6) | 266 / 67.6<br>(266 / 67.6) | 268 / 67.6<br>(268 / 67.6) |
| | All (log-uniform) | 67.7 / 9.9<br>(67.7 / 9.8) | 155 / 38.8<br>(155 / 38.9) | 155 / 38.8<br>(154 / 38.8) | 155 / 38.8<br>(156 / 38.8) |
| `mathri_sinhcf_cr_x8` | [-π/2, π/2] | 253 / 24.7<br>(254 / 24.6) | 374 / 46.0<br>(374 / 46.2) | 374 / 46.0<br>(375 / 46.1) | 385 / 47.2<br>(386 / 47.6) |
| | All (log-uniform) | 141 / 11.8<br>(142 / 12.1) | 245 / 29.3<br>(245 / 29.4) | 246 / 29.4<br>(247 / 29.4) | 255 / 30.8<br>(257 / 30.9) |
| `mathri_sinhcf_cr_x16` | [-π/2, π/2] | 432 / 25.5<br>(430 / 25.6) | 594 / 36.5<br>(592 / 36.3) | 594 / 36.4<br>(593 / 36.3) | 607 / 37.0<br>(605 / 36.9) |
| | All (log-uniform) | 283 / 16.3<br>(281 / 16.1) | 433 / 26.5<br>(431 / 26.4) | 433 / 26.5<br>(432 / 26.3) | 443 / 26.9<br>(441 / 26.8) |
| `mathri_sinhcf_p0` | [-π/2, π/2] | 68.1 / 11.1<br>(68.1 / 11.1) | 151 / 152<br>(151 / 153) | 151 / 152<br>(151 / 153) | 151 / 152<br>(151 / 153) |
| | All (log-uniform) | 22.1 / 17.6<br>(22.0 / 17.6) | 107 / 106<br>(107 / 106) | 107 / 106<br>(107 / 106) | 107 / 106<br>(107 / 106) |
| `mathri_sinhcf_p0_x4` | [-π/2, π/2] | 77.8 / 6.7<br>(77.8 / 6.7) | 166 / 42.6<br>(166 / 43.0) | 166 / 42.9<br>(166 / 42.9) | 166 / 43.0<br>(166 / 42.9) |
| | All (log-uniform) | 46.8 / 5.6<br>(46.8 / 5.6) | 129 / 32.5<br>(129 / 32.5) | 129 / 32.3<br>(129 / 32.3) | 129 / 32.3<br>(129 / 32.4) |
| `mathri_sinhcf_p0_x8` | [-π/2, π/2] | 108 / 6.2<br>(108 / 6.2) | 195 / 23.8<br>(195 / 23.8) | 195 / 24.0<br>(198 / 24.1) | 195 / 23.7<br>(198 / 24.1) |
| | All (log-uniform) | 87.3 / 6.0<br>(87.8 / 6.1) | 182 / 21.2<br>(182 / 21.3) | 182 / 21.2<br>(182 / 21.3) | 182 / 21.2<br>(182 / 21.3) |
| `mathri_sinhcf_p0_x16` | [-π/2, π/2] | 137 / 6.2<br>(137 / 6.2) | 234 / 14.2<br>(234 / 14.1) | 234 / 14.2<br>(234 / 14.2) | 234 / 14.2<br>(234 / 14.2) |
| | All (log-uniform) | 126 / 5.9<br>(126 / 5.9) | 225 / 13.7<br>(224 / 13.7) | 225 / 13.7<br>(226 / 13.7) | 225 / 13.7<br>(226 / 13.7) |

## The binary32 program

`mathri_sinhcf_p0` (`Mathri/Special/Sinhc/F32/Fn.lean`) is within an ulp on every finite input whose result is finite, with
no axiom (`Mathri.Special.Sinhc.F32.shcFmaFn_spec`, and `shcFn_spec` for the FMA-free program):

    |x| < 2^-14                 1
    |x| ≥ 0x1.77d5dcp6          +∞
    otherwise                   h = |x|/2, exact
                                round(sinh(h)·cosh(h)/h), in binary64

* Below `2^-14`, `|sinhc x - 1| ≤ x²/5 < 2^-30` (`Mathri.Special.Sinhc.sinhc_small`).
* `sinh h` and `cosh h` are the kernels of the FMA-free `mathri_sinhf_p0` ([sinhf.md](sinhf.md)), within `2^-28` and
  `2^-29` relatively (with FMA, the same with the last step of the reduction, the polynomials and the two
  combinations fused, within `2^-27` and `2^-28`: `Mathri/Special/Sinhc/F32/Fma.lean`), from one reduction and one evaluation of their polynomials. They are proved up to
  `|x| ≈ 89.4`, where `sinhf` overflows; halving the argument reaches past `93.96`.
* The quotient is within `2^-25.8` relatively before the one rounding to binary32, which gives one of the two
  neighbours.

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
no axiom (`Mathri.Special.Sinhc.F64.P0.Gen.certifiedFma` with FMA, `certified` without; the two differ in the kernel of
`exp` and in the exact products, `Mathri.F64.FmaChoice`). With `a = |x|`:

    a < 2^-26                       1
    a < 1/8                         1 + a²·(1/6 + a²·(1/120 + a²·(1/5040 + a²/362880)))
    a < 26                          (s + l)/a, rounded once, s + l ≈ sinh a
    a < 0x1.668687662925cp9         2^k·((hi + t)/a), hi + t ≈ sinh(a)/2^k
    otherwise                       +∞, from ≈ 717.05 on

* Below `1/8` Taylor's remainder is under `2^-55`, and the sum that is rounded last is at least 1.
* From there on, `s + l` and `hi + t` are the middle and big paths of `mathri_sinh_p0` before their last
  addition: `(e^a - e^-a)/2` from two runs of the kernel of `exp` of the build, and `(e^(a/2))²/2^(k+1)` with the
  square's error by an FMA or Dekker's. They
  are within `9·2^-59` relatively (`e^-a` is below `2^-74` of `e^a` on the big path).
* `Mathri.Special.Sinc.dqPair`, which `sinc` runs too, divides the pair by `a`: within `2^-55` relatively before its one rounding
  (`dqPair_wide`), so that the result is one of the two neighbours. The big path then scales through the exponent
  field, exactly.
* The binary64 just below the threshold gives at most `2^1024·(1 - 2^-44)`, the next one `2^1024` or more
  (`Mathri.Special.Sinhc.ovf_lo64`, `ovf_hi64`).

## Tests

`tests/ext_sinhc.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every
magnitude, more of them around the overflow threshold (`tools/check_ext.py`).
