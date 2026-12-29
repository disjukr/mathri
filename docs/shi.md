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
| | All (log-uniform) | 30.6 / 19.6<br>(33.4 / 20.0) | 114 / 117<br>(119 / 120) | 116 / 117<br>(119 / 119) | 114 / 116<br>(119 / 119) |
| `mathri_shi_p0_x2` | [-π/2, π/2] | 70.1 / 16.9<br>(77.6 / 19.7) | 155 / 79.6<br>(161 / 82.2) | 155 / 79.5<br>(160 / 82.1) | 155 / 79.6<br>(161 / 82.1) |
| | All (log-uniform) | 61.0 / 21.2<br>(63.8 / 21.3) | 141 / 71.7<br>(143 / 73.0) | 141 / 71.7<br>(143 / 72.9) | 141 / 71.7<br>(143 / 73.2) |
| `mathri_shi_p0_x4` | [-π/2, π/2] | 112 / 18.1<br>(123 / 20.9) | 202 / 47.5<br>(224 / 53.2) | 202 / 47.6<br>(224 / 53.3) | 203 / 47.5<br>(224 / 53.1) |
| | All (log-uniform) | 125 / 24.7<br>(127 / 25.9) | 212 / 50.0<br>(215 / 50.9) | 213 / 50.0<br>(216 / 50.9) | 213 / 50.0<br>(215 / 50.9) |
| `mathri_shi_p0_x8` | [-π/2, π/2] | 161 / 16.4<br>(180 / 19.0) | 268 / 32.3<br>(287 / 34.6) | 268 / 32.4<br>(287 / 34.5) | 268 / 32.4<br>(286 / 34.7) |
| | All (log-uniform) | 203 / 24.7<br>(218 / 26.0) | 317 / 38.7<br>(324 / 39.5) | 317 / 38.7<br>(326 / 39.7) | 317 / 38.7<br>(324 / 39.6) |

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
