# `mathri_shif_*`: binary32 `shi`

`shi x = Shi(x) = ∫₀ˣ sinh(t)/t dt`, the hyperbolic sine integral. It is odd and increasing, about `x` near `0` and about `e^x/(2x)` for large `x`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_Shi` | [-π/2, π/2] | 284 / 152 | 284 / 151 | 283 / 151 | 283 / 151 |
| | All (log-uniform) | 78.5 / 54.8 | 78.1 / 54.1 | 78.4 / 53.7 | 78.3 / 53.9 |
| Cephes `shichif` | [-π/2, π/2] | 140 / 116 | 138 / 114 | 138 / 113 | 139 / 113 |
| | All (log-uniform) | 57.0 / 40.8 | 56.5 / 40.5 | 56.5 / 40.4 | 56.4 / 40.4 |
| `mathri_shif_p0` | [-π/2, π/2] | 141 / 20.8<br>(141 / 20.8) | 221 / 223<br>(222 / 223) | 221 / 223<br>(222 / 223) | 221 / 223<br>(222 / 223) |
| | All (log-uniform) | 96.1 / 21.9<br>(96.1 / 21.9) | 177 / 176<br>(178 / 178) | 177 / 177<br>(178 / 178) | 177 / 176<br>(178 / 178) |
| `mathri_shif_p0_x4` | [-π/2, π/2] | 152 / 13.9<br>(152 / 14.0) | 237 / 60.5<br>(237 / 60.5) | 237 / 60.5<br>(237 / 60.5) | 235 / 60.5<br>(237 / 60.5) |
| | All (log-uniform) | 152 / 15.8<br>(152 / 15.7) | 237 / 61.6<br>(238 / 61.6) | 237 / 61.6<br>(237 / 61.5) | 235 / 60.0<br>(237 / 61.6) |
| `mathri_shif_p0_x8` | [-π/2, π/2] | 187 / 11.0<br>(187 / 11.0) | 277 / 33.3<br>(274 / 33.4) | 277 / 33.3<br>(274 / 33.5) | 277 / 33.3<br>(274 / 33.5) |
| | All (log-uniform) | 197 / 13.0<br>(196 / 13.0) | 287 / 34.5<br>(288 / 34.9) | 287 / 34.5<br>(288 / 34.9) | 287 / 34.5<br>(288 / 34.9) |
| `mathri_shif_p0_x16` | [-π/2, π/2] | 218 / 9.9<br>(217 / 9.9) | 318 / 19.4<br>(318 / 19.4) | 317 / 19.4<br>(318 / 19.4) | 318 / 19.4<br>(319 / 19.4) |
| | All (log-uniform) | 253 / 12.6<br>(252 / 12.6) | 351 / 21.6<br>(351 / 21.5) | 351 / 21.6<br>(352 / 21.6) | 351 / 21.6<br>(350 / 21.6) |

## What it promises

`mathri_shif_p0` is within an ulp for every finite binary32 with `|Shi(x)| < 2^128`, that is `|x| < 93.9479…`, and gives `±∞` beyond (`Mathri.Special.Shi.F32.P0.Gen.p0`, `p0NoFma`). `±0` give `±0`, `±∞` give `±∞`, NaN gives NaN. Every name `mathri_shif_p0`, `_p1`, … runs it. The proof is for round-to-nearest, which the C sets for the call. It uses no axiom but Lean's three. There is no `_cr` or `_in` version: the hard cases have not been searched.

## The program

On `a = |x|`, in binary64, with the sign of `x` put back before the one rounding to binary32 (`Mathri/Special/Shi/F32/P0/Fn.lean`):

    0 < a < 12:           y = (2^18·a)·S(a·a/512)     23 terms of Σ_k a^(2k)/((2k+1)(2k+1)!)
    12 ≤ a < 93.9479…:    y = E·P(12/a - 9/16)/a      E = e^a, P of degree 14
    a ≥ 93.9479…:         y = 2^200                   which rounds to +∞

`P` interpolates `x·e^(-x)·Shi(x)` at 15 Chebyshev nodes ([`tools/gen_shif.py`](../tools/gen_shif.py)). `E` is the binary64 exponential of `Mathri.Exp.expE`, within `5/2^54` in every mode. With FMA the two polynomials take one FMA per step and `E` comes from `Mathri.Erfc.expEF`, within the same bound, its last step one FMA (`Gen.p0`); the FMA-free ladder runs `Gen.p0NoFma`. One proof covers both.

## The proof

`y` is within `2^-26·Shi(a)` of `Shi(a)` (`Mathri.Special.Shi.val_spec`), which makes its rounding faithful. `Shi` is known only through its derivative `sinh(x)/x`:

- if `|D'| ≤ B'` and `|D| ≤ B` at the left end of an interval, `|D| ≤ B` on all of it (`barrier`);
- the series: the derivative of a partial sum misses `sinh(x)/x` by the remainder of the series of `e^x` (`abs_series_sub_le`);
- `P`: the derivative of `e^x·P(12/x - 9/16)/x` is `e^x/x` times a polynomial in `12/x`. That polynomial is within `2^-26` of `(1 - e^(-2x))/2`, checked on 64 pieces, so that the error stays below `2^-28·e^x/x` from `12` on (`far_spec`). At `12`, `P` is compared with 40 terms of the series and a rational enclosure of `e^-12` (`P_base`);
- the ends of the range follow from `P` and enclosures of `e^-x` at the two binary32 around `Shi(x) = 2^128` (`shiR_over`, `shiR_under`).

The checks on rationals are in `Mathri/Special/Shi/F32/P0/Cert.lean`.

## Tests

`tests/ext_shi.c` compares the printed C with the series in MPFR on random inputs and at the ends of the program's branches, in RN, RD, RU and RZ, the SPMD versions included:

    tools/leanw.py python3 tools/mini_emit.py build/mini Shi && tools/check_ext.py --c build/mini shi
