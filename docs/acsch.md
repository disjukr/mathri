# `mathri_acschf_*` and `mathri_acsch_*`

`acsch(x) = asinh(1/x)` for `x ≠ 0`: `±0` give `±∞` (division by zero), `±∞` give `±0`, NaN gives NaN.

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_acschf_p0` | within 1 ulp | `Mathri.Special.Acsch.F32.P0.Gen.certified` |
| `mathri_acsch_p0` | within 1 ulp | `Mathri.Special.Acsch.F64.P0.Gen.certified` |
| `mathri_acsch_p2` (work version) | within 4 ulp | `Mathri.Special.Acsch.F64.P2.Gen.certified` |

No axiom, no FMA: one program serves both ladders.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_acsch_p0` | [-π/2, π/2] | 114 / 39.0<br>(115 / 39.2) | 194 / 196<br>(195 / 196) | 194 / 196<br>(195 / 196) | 194 / 196<br>(195 / 196) |
| | All (log-uniform) | 73.5 / 30.2<br>(73.7 / 30.2) | 156 / 158<br>(156 / 158) | 156 / 158<br>(157 / 157) | 157 / 158<br>(157 / 158) |
| `mathri_acsch_p0_x2` | [-π/2, π/2] | 115 / 25.4<br>(118 / 25.7) | 202 / 102<br>(201 / 102) | 202 / 102<br>(201 / 102) | 202 / 102<br>(201 / 102) |
| | All (log-uniform) | 99.0 / 23.4<br>(101 / 23.6) | 183 / 92.7<br>(184 / 92.7) | 183 / 92.8<br>(184 / 92.8) | 183 / 92.8<br>(184 / 92.8) |
| `mathri_acsch_p0_x4` | [-π/2, π/2] | 152 / 24.5<br>(152 / 24.5) | 242 / 58.4<br>(242 / 58.3) | 243 / 58.3<br>(242 / 58.4) | 242 / 58.3<br>(242 / 58.3) |
| | All (log-uniform) | 146 / 22.5<br>(146 / 22.5) | 240 / 58.0<br>(240 / 58.1) | 240 / 58.0<br>(239 / 58.0) | 240 / 58.0<br>(239 / 58.0) |
| `mathri_acsch_p0_x8` | [-π/2, π/2] | 219 / 22.6<br>(220 / 22.6) | 319 / 38.8<br>(318 / 38.7) | 319 / 38.8<br>(318 / 38.9) | 318 / 38.8<br>(319 / 38.7) |
| | All (log-uniform) | 206 / 20.6<br>(206 / 20.6) | 305 / 37.5<br>(306 / 37.5) | 306 / 37.4<br>(305 / 37.2) | 306 / 37.5<br>(305 / 37.4) |
| `mathri_acschf_p0` | [-π/2, π/2] | 109 / 28.0<br>(109 / 28.2) | 190 / 194<br>(192 / 195) | 190 / 194<br>(192 / 195) | 190 / 194<br>(192 / 195) |
| | All (log-uniform) | 82.4 / 32.4<br>(82.9 / 32.5) | 159 / 162<br>(158 / 161) | 159 / 162<br>(158 / 161) | 159 / 162<br>(158 / 161) |
| `mathri_acschf_p0_x4` | [-π/2, π/2] | 141 / 20.0<br>(143 / 20.2) | 219 / 56.2<br>(218 / 56.4) | 220 / 56.1<br>(218 / 56.2) | 219 / 56.0<br>(218 / 56.4) |
| | All (log-uniform) | 145 / 23.3<br>(146 / 23.4) | 226 / 58.1<br>(227 / 58.6) | 226 / 58.1<br>(227 / 58.6) | 225 / 58.1<br>(228 / 58.5) |
| `mathri_acschf_p0_x8` | [-π/2, π/2] | 194 / 18.1<br>(196 / 18.4) | 287 / 34.8<br>(288 / 35.3) | 286 / 34.9<br>(288 / 35.4) | 286 / 34.9<br>(288 / 35.4) |
| | All (log-uniform) | 201 / 19.0<br>(202 / 19.4) | 294 / 35.7<br>(295 / 36.1) | 292 / 35.7<br>(294 / 36.1) | 293 / 35.7<br>(295 / 36.1) |
| `mathri_acschf_p0_x16` | [-π/2, π/2] | 363 / 20.6<br>(356 / 20.4) | 467 / 28.6<br>(463 / 28.3) | 468 / 28.6<br>(464 / 28.4) | 468 / 28.6<br>(463 / 28.3) |
| | All (log-uniform) | 371 / 21.2<br>(364 / 21.0) | 475 / 29.1<br>(470 / 28.9) | 475 / 29.1<br>(471 / 29.0) | 473 / 29.1<br>(471 / 28.9) |

## `mathri_acsch_p0`

`Mathri/Special/Acsch/F64/P0/Fn.lean`, with `a = |x|`, on the FMA-free double-double logarithm of `asinh_p0` (`log X + c`,
rounded once):

    0 < a < 2^-1000:     log X + C          X = 1/(2^56·a), C = 57·log 2
    2^-1000 ≤ a < 2^26:  log X + (c + e)    (X, c) the arguments of asinh t, t = 1/a rounded
    2^26 ≤ a:            1/a

The rounding of `t` alone would cost an ulp. Its residual `1 - t·a` is exact (Dekker's product), and
`e = (1 - t·a)/√(1 + a²)` is the first-order term of `asinh(1/a) - asinh t`, right to about `2^-101`
(`Mathri.Real.arsinh_recip`), so that only the last rounding counts.

## `mathri_acsch_p2`

With `a = |x|`, the binary64 program (`Mathri/Special/Acsch/F64/Fn.lean`) is

    0 < a < 2^-1000:     asinh(1/(2^100·a)) + 100·log 2
    2^-1000 ≤ a < 2^27:  asinh(1/a)
    2^27 ≤ a:            1/a

on the FMA-free `asinh_p0`. `asinh` is concave on `[0, ∞)` and `0` at `0`, so the relative error of the rounded
`1/a` is no larger in the result (`Mathri.Real.SubHom.err`). The first branch, where `1/a` can overflow, uses
`asinh t = log(2t)` to `1/(2t)` (`Mathri/Special/Acsch/F64/Big.lean`).

## `mathri_acschf_p0`

`log(t + √(t² + 1))`, `t = 1/|x|`, with the sign of `x`, in binary64 in the caller's mode, rounded to nearest on its words, within an ulp in every mode with no axiom ([`Gen.lean`](../Mathri/Special/Acsch/F32/P0/Gen.lean)). One program, without FMA, serves every mode and every target.
