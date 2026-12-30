# `mathri_shi_*`: `shi` in binary64

`shi x = Shi(x) = ∫₀ˣ sinh(t)/t dt`, the hyperbolic sine integral, odd and increasing, about `x` near `0` and `e^x/(2x)` for
large `x`. The binary32 functions are in [shif.md](shif.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_Shi` | [-π/2, π/2] | 277 / 149 | 277 / 149 | 277 / 149 | 277 / 149 |
| | All (log-uniform) | 53.7 / 42.3 | 54.0 / 42.4 | 53.9 / 42.4 | 54.0 / 42.2 |
| Cephes `shichi` | [-π/2, π/2] | 224 / 194 | 226 / 194 | 226 / 196 | 227 / 196 |
| | All (log-uniform) | 53.9 / 42.4 | 53.8 / 41.6 | 54.0 / 41.5 | 53.8 / 41.6 |
| `mathri_shi_p0` | [-π/2, π/2] | 57.4 / 13.6<br>(69.8 / 16.6) | 135 / 135<br>(147 / 148) | 135 / 135<br>(147 / 148) | 135 / 135<br>(147 / 148) |
| | All (log-uniform) | 30.6 / 19.6<br>(33.6 / 19.9) | 116 / 117<br>(119 / 120) | 115 / 116<br>(119 / 119) | 116 / 117<br>(119 / 119) |
| `mathri_shi_p0_x2` | [-π/2, π/2] | 69.8 / 16.8<br>(77.7 / 19.6) | 155 / 79.2<br>(160 / 82.0) | 155 / 79.3<br>(160 / 82.0) | 155 / 79.4<br>(160 / 82.0) |
| | All (log-uniform) | 61.5 / 20.9<br>(63.9 / 21.2) | 142 / 71.9<br>(143 / 72.5) | 141 / 71.7<br>(143 / 72.9) | 142 / 71.8<br>(143 / 72.7) |
| `mathri_shi_p0_x4` | [-π/2, π/2] | 112 / 17.4<br>(122 / 20.8) | 209 / 48.3<br>(216 / 51.5) | 209 / 48.5<br>(216 / 51.5) | 209 / 48.3<br>(216 / 51.5) |
| | All (log-uniform) | 119 / 22.4<br>(118 / 23.7) | 212 / 49.2<br>(209 / 50.0) | 212 / 49.4<br>(209 / 49.5) | 217 / 49.8<br>(209 / 49.8) |
| `mathri_shi_p0_x8` | [-π/2, π/2] | 161 / 15.5<br>(176 / 18.1) | 258 / 31.4<br>(277 / 33.8) | 257 / 31.3<br>(280 / 33.7) | 257 / 31.2<br>(277 / 33.6) |
| | All (log-uniform) | 213 / 23.7<br>(215 / 25.1) | 311 / 38.0<br>(321 / 39.1) | 312 / 38.0<br>(319 / 38.8) | 312 / 38.1<br>(320 / 38.8) |

## What it promises

`mathri_shi_p0` is within an ulp for every finite binary64 with `|Shi(x)| < 2^1024`, that is `|x| < 717.04…`, and gives `±∞`
beyond (`Mathri.Special.Shi.F64.P0.Gen.p0`). `±0` give `±0`, `±∞` give `±∞`, NaN gives NaN. Every name `mathri_shi_p0`,
`_p1`, … runs it. The proof is for round-to-nearest, and uses no axiom but Lean's three. There is no `_cr` or `_in` version:
the hard cases have not been searched.

## The program

On `a = |x|`, with the sign of `x` put back at the end (`Mathri/Special/Shi/F64/Fn.lean`):

    a < 1/4         x + x·r, r = x²·(1/18 + x²/600 + …)
    1/4 ≤ a < 22    the row of a: Shi(c + z), z = a - c exact; 16 centers c to a binade below 8, then c = k/4
    22 ≤ a < 718    Ei(a)/2 = h(1/a)/(2a)·e^a       as mathri_expint_p0
    otherwise       out of line: overflow, infinities, NaN

`Shi(a) = (Ei(a) + E₁(a))/2`, and from 22 on `E₁(a)` is too small to matter. The rows are those of [expint.md](expint.md),
in tables of their own ([`tools/gen_shichi64.py`](../tools/gen_shichi64.py)): 128 rows up to 19.875, and 16 from there on.
`mathri_chi_p0` ([chi.md](chi.md)) shares the program from `1/4` on (`Mathri/Special/Shi/F64/Body.lean`).

## The proof

The polynomials of the rows are compared with the Taylor polynomials of the series of `Shi` at their centers, in integers
(`Mathri.Special.F64.LogRow.rowOK`). For large `a` the proof is that of [expint.md](expint.md), with `E₁(a)` added to the
error (`Mathri.Special.Shi.F64.hyp_far`). The result is `Mathri.Special.Shi.F64.P0.Gen.sound`.

## Tests

`tests/ext_shi64.c` compares the function and its SPMD versions with the series in MPFR on random inputs and at the ends of
the program's ranges (`tools/check_ext.py`).
