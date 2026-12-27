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
| `mathri_acsch_p0` | [-π/2, π/2] | 114 / 38.7<br>(113 / 38.1) | 199 / 200<br>(196 / 197) | 200 / 201<br>(199 / 202) | 198 / 201<br>(199 / 202) |
| | All (log-uniform) | 73.9 / 30.3<br>(73.8 / 30.2) | 159 / 159<br>(158 / 158) | 158 / 158<br>(160 / 158) | 158 / 158<br>(159 / 158) |
| `mathri_acsch_p0_x2` | [-π/2, π/2] | 115 / 25.1<br>(115 / 25.0) | 200 / 100<br>(200 / 100) | 200 / 100<br>(200 / 100) | 200 / 100<br>(200 / 100) |
| | All (log-uniform) | 98.2 / 23.1<br>(98.0 / 23.0) | 181 / 92.2<br>(182 / 92.6) | 182 / 92.4<br>(182 / 92.7) | 182 / 92.4<br>(182 / 92.5) |
| `mathri_acsch_p0_x4` | [-π/2, π/2] | 150 / 24.9<br>(150 / 24.9) | 244 / 58.9<br>(244 / 59.0) | 244 / 59.2<br>(244 / 59.0) | 245 / 59.1<br>(244 / 59.0) |
| | All (log-uniform) | 147 / 22.5<br>(147 / 22.4) | 238 / 57.8<br>(238 / 57.8) | 238 / 57.9<br>(238 / 57.8) | 238 / 57.8<br>(238 / 57.8) |
| `mathri_acsch_p0_x8` | [-π/2, π/2] | 218 / 24.2<br>(218 / 23.5) | 328 / 39.7<br>(329 / 39.5) | 329 / 39.6<br>(329 / 39.5) | 328 / 39.6<br>(329 / 39.6) |
| | All (log-uniform) | 207 / 22.1<br>(208 / 22.0) | 312 / 37.9<br>(313 / 37.8) | 312 / 37.8<br>(312 / 37.8) | 312 / 37.9<br>(313 / 37.9) |
| `mathri_acschf_p0` | [-π/2, π/2] | 109 / 28.1<br>(109 / 28.2) | 190 / 191<br>(191 / 191) | 190 / 191<br>(191 / 191) | 190 / 191<br>(191 / 191) |
| | All (log-uniform) | 82.6 / 33.0<br>(82.5 / 33.1) | 160 / 162<br>(160 / 162) | 159 / 162<br>(160 / 162) | 159 / 162<br>(160 / 163) |
| `mathri_acschf_p0_x4` | [-π/2, π/2] | 153 / 20.2<br>(152 / 20.2) | 224 / 57.5<br>(224 / 57.8) | 224 / 57.5<br>(224 / 57.8) | 224 / 57.7<br>(224 / 57.7) |
| | All (log-uniform) | 158 / 24.2<br>(158 / 24.1) | 238 / 60.5<br>(238 / 60.8) | 238 / 60.4<br>(237 / 60.9) | 238 / 60.3<br>(238 / 60.9) |
| `mathri_acschf_p0_x8` | [-π/2, π/2] | 195 / 18.3<br>(195 / 18.4) | 292 / 35.4<br>(291 / 35.3) | 291 / 35.3<br>(291 / 35.4) | 291 / 35.4<br>(291 / 35.2) |
| | All (log-uniform) | 203 / 19.8<br>(203 / 19.8) | 297 / 36.0<br>(297 / 36.1) | 298 / 36.0<br>(297 / 36.0) | 298 / 36.1<br>(298 / 36.1) |
| `mathri_acschf_p0_x16` | [-π/2, π/2] | 358 / 21.3<br>(358 / 21.3) | 472 / 28.4<br>(469 / 28.5) | 472 / 28.4<br>(470 / 28.4) | 472 / 28.5<br>(469 / 28.6) |
| | All (log-uniform) | 367 / 22.1<br>(367 / 21.9) | 482 / 29.1<br>(479 / 29.1) | 480 / 29.3<br>(479 / 29.2) | 481 / 29.3<br>(480 / 29.1) |

## `mathri_acsch_p0`

`Mathri/Special/Acsch/F64/P0/Fn.lean`, with `a = |x|`, on the FMA-free double-double logarithm of `asinh_p0` (`log X + c`,
rounded once):

    0 < a < 2^-1000:     log X + C          X = 1/(2^56·a), C = 57·log 2
    2^-1000 ≤ a < 2^26:  log X + (c + e)    (X, c) the arguments of asinh t, t = 1/a rounded
    2^26 ≤ a:            1/a

The rounding of `t` alone would cost an ulp. Its residual `1 - t·a` is exact (Dekker's product), and
`e = (1 - t·a)/√(1 + a²)` is the first-order term of `asinh(1/a) - asinh t`, right to about `2^-101`
(`Mathri.Real.arsinh_recip`), so that only the last rounding counts.

## `mathri_acsch_p2` and `mathri_acschf_p0`

With `a = |x|`, the binary64 program (`Mathri/Special/Acsch/F64/Fn.lean`) is

    0 < a < 2^-1000:     asinh(1/(2^100·a)) + 100·log 2
    2^-1000 ≤ a < 2^27:  asinh(1/a)
    2^27 ≤ a:            1/a

on the FMA-free `asinh_p0`. `asinh` is concave on `[0, ∞)` and `0` at `0`, so the relative error of the rounded
`1/a` is no larger in the result (`Mathri.Real.SubHom.err`). The first branch, where `1/a` can overflow, uses
`asinh t = log(2t)` to `1/(2t)` (`Mathri/Special/Acsch/F64/Big.lean`).

The binary32 program (`Mathri.IR.via64`) runs it on the binary32 argument and rounds once.
