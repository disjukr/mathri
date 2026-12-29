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
| `mathri_shi_p0` | [-π/2, π/2] | 57.8 / 13.6<br>(70.1 / 16.6) | 135 / 135<br>(147 / 147) | 135 / 135<br>(147 / 147) | 135 / 135<br>(147 / 147) |
| | All (log-uniform) | 30.6 / 19.7<br>(33.4 / 20.0) | 115 / 117<br>(120 / 120) | 115 / 117<br>(119 / 120) | 115 / 117<br>(120 / 120) |
| `mathri_shi_p0_x2` | [-π/2, π/2] | 70.7 / 16.8<br>(78.5 / 19.8) | 154 / 79.0<br>(160 / 81.7) | 154 / 78.9<br>(159 / 81.6) | 154 / 78.8<br>(160 / 81.6) |
| | All (log-uniform) | 60.8 / 20.9<br>(63.1 / 21.3) | 142 / 71.8<br>(143 / 72.7) | 142 / 71.9<br>(143 / 72.8) | 141 / 71.7<br>(143 / 72.6) |
| `mathri_shi_p0_x4` | [-π/2, π/2] | 113 / 18.1<br>(124 / 21.2) | 204 / 48.0<br>(222 / 52.1) | 204 / 48.1<br>(217 / 51.8) | 204 / 48.0<br>(217 / 51.8) |
| | All (log-uniform) | 122 / 23.5<br>(123 / 25.1) | 209 / 48.9<br>(214 / 50.9) | 209 / 48.9<br>(214 / 51.0) | 209 / 48.9<br>(215 / 51.1) |
| `mathri_shi_p0_x8` | [-π/2, π/2] | 164 / 17.2<br>(178 / 19.0) | 269 / 32.4<br>(283 / 34.3) | 269 / 32.2<br>(285 / 34.3) | 268 / 32.3<br>(284 / 34.3) |
| | All (log-uniform) | 210 / 25.1<br>(215 / 25.6) | 321 / 39.2<br>(321 / 39.2) | 321 / 39.2<br>(326 / 39.7) | 321 / 39.2<br>(322 / 39.2) |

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
