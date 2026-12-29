# `mathri_zeta_*` and `mathri_zetaf_*`: the Hurwitz zeta function `ζ(s, q) = Σ_{n ≥ 0} (n + q)^-s`

The function of two arguments of SciPy (`scipy.special.zeta(s, q)`) and Cephes (`zeta(s, q)`), for `s > 1` and `q > 0`.
`ζ(s, 1)` is the Riemann zeta function, which has a program of its own for every real `s`
([riemann_zeta.md](riemann_zeta.md)).

Outside the domain:

| Input | Result | SciPy, Cephes |
|---|---|---|
| `s = 1` (any `q` but NaN) | `+∞`, the limit from the right | the same |
| `s < 1`, `-∞` included | NaN | the same |
| `s > 1`, `q = ±0` or a negative integer | `+∞` | the same |
| `s > 1`, any other `q < 0` | NaN | the sum at an integer `s`, NaN otherwise |
| `s > 1`, `q = +∞` | 0 | |
| `s = +∞`, `q > 0` | the limit: `+∞` for `q < 1`, 1 for `q = 1`, 0 for `q > 1` | |

The one input where the sum exists and `mathri_zeta` and `mathri_zetaf` do not give it is a negative `q` that is not an
integer with an integer `s`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_hzeta` | (1, 1+π/2] × (0, π/2] | 342 / 337 | 342 / 337 | 342 / 337 | 342 / 337 |
| | All (log-uniform) | 66.8 / 66.7 | 66.9 / 66.7 | 66.8 / 66.7 | 66.9 / 66.6 |
| Cephes `zetaf` | (1, 1+π/2] × (0, π/2] | 2279 / 2171 | 2276 / 2172 | 2278 / 2170 | 2282 / 2172 |
| | All (log-uniform) | 616 / 510 | 648 / 538 | 601 / 529 | 642 / 528 |
| `mathri_zetaf_p0` | (1, 1+π/2] × (0, π/2] | 82.1 / 67.5<br>(—) | 224 / 226<br>(—) | 224 / 227<br>(—) | 223 / 226<br>(—) |
| | All (log-uniform) | 81.1 / 67.9<br>(—) | 226 / 227<br>(—) | 227 / 227<br>(—) | 227 / 227<br>(—) |
| `mathri_zetaf_p0_x4` | (1, 1+π/2] × (0, π/2] | 238 / 57.2<br>(—) | 367 / 90.9<br>(—) | 367 / 91.0<br>(—) | 367 / 90.9<br>(—) |
| | All (log-uniform) | 239 / 57.5<br>(—) | 368 / 91.3<br>(—) | 368 / 91.3<br>(—) | 368 / 91.2<br>(—) |
| `mathri_zetaf_p0_x8` | (1, 1+π/2] × (0, π/2] | 442 / 54.4<br>(—) | 571 / 69.7<br>(—) | 571 / 69.7<br>(—) | 571 / 69.7<br>(—) |
| | All (log-uniform) | 442 / 54.4<br>(—) | 572 / 69.7<br>(—) | 571 / 69.8<br>(—) | 571 / 69.8<br>(—) |
| `mathri_zetaf_p0_x16` | (1, 1+π/2] × (0, π/2] | 875 / 54.2<br>(—) | 997 / 62.1<br>(—) | 1000 / 62.1<br>(—) | 998 / 62.0<br>(—) |
| | All (log-uniform) | 875 / 54.2<br>(—) | 997 / 61.9<br>(—) | 999 / 62.1<br>(—) | 992 / 61.9<br>(—) |
| `mathri_zetaf_p0_nofma` | (1, 1+π/2] × (0, π/2] | —<br>(126 / 121) | —<br>(267 / 286) | —<br>(267 / 285) | —<br>(267 / 285) |
| | All (log-uniform) | —<br>(126 / 122) | —<br>(279 / 286) | —<br>(268 / 286) | —<br>(274 / 286) |
| `mathri_zetaf_p0_nofma_x4` | (1, 1+π/2] × (0, π/2] | —<br>(285 / 69.8) | —<br>(421 / 105) | —<br>(421 / 105) | —<br>(421 / 105) |
| | All (log-uniform) | —<br>(285 / 70.2) | —<br>(424 / 105) | —<br>(423 / 105) | —<br>(423 / 105) |
| `mathri_zetaf_p0_nofma_x8` | (1, 1+π/2] × (0, π/2] | —<br>(570 / 69.1) | —<br>(709 / 86.8) | —<br>(708 / 86.8) | —<br>(709 / 86.8) |
| | All (log-uniform) | —<br>(571 / 69.4) | —<br>(709 / 86.8) | —<br>(709 / 86.8) | —<br>(708 / 87.0) |
| `mathri_zetaf_p0_nofma_x16` | (1, 1+π/2] × (0, π/2] | —<br>(1138 / 69.9) | —<br>(1255 / 77.5) | —<br>(1255 / 77.6) | —<br>(1254 / 77.5) |
| | All (log-uniform) | —<br>(1139 / 70.0) | —<br>(1256 / 77.6) | —<br>(1257 / 77.6) | —<br>(1257 / 77.6) |
| GSL `gsl_sf_hzeta` | (1, 1+π/2] × (0, π/2] | 339 / 335 | 339 / 335 | 339 / 335 | 340 / 335 |
| | All (log-uniform) | 53.2 / 53.8 | 53.0 / 53.7 | 53.1 / 53.8 | 53.5 / 54.2 |
| Cephes `zeta` | (1, 1+π/2] × (0, π/2] | 3199 / 3084 | 3186 / 3089 | 3222 / 3120 | 3204 / 3085 |
| | All (log-uniform) | 1316 / 1235 | 1282 / 1193 | 1394 / 1319 | 1301 / 1194 |
| `mathri_zeta_p0` | (1, 1+π/2] × (0, π/2] | 141 / 134<br>(—) | 274 / 278<br>(—) | 274 / 278<br>(—) | 274 / 278<br>(—) |
| | All (log-uniform) | 29.1 / 29.1<br>(—) | 114 / 114<br>(—) | 113 / 114<br>(—) | 112 / 113<br>(—) |
| `mathri_zeta_p0_x2` | (1, 1+π/2] × (0, π/2] | 219 / 105<br>(—) | 367 / 183<br>(—) | 366 / 183<br>(—) | 366 / 183<br>(—) |
| | All (log-uniform) | 67.5 / 30.4<br>(—) | 163 / 81.5<br>(—) | 163 / 81.4<br>(—) | 163 / 81.2<br>(—) |
| `mathri_zeta_p0_x4` | (1, 1+π/2] × (0, π/2] | 459 / 106<br>(—) | 583 / 144<br>(—) | 583 / 144<br>(—) | 582 / 144<br>(—) |
| | All (log-uniform) | 138 / 32.0<br>(—) | 245 / 58.9<br>(—) | 245 / 58.7<br>(—) | 245 / 59.0<br>(—) |
| `mathri_zeta_p0_x8` | (1, 1+π/2] × (0, π/2] | 880 / 108<br>(—) | 1004 / 125<br>(—) | 1004 / 125<br>(—) | 1003 / 125<br>(—) |
| | All (log-uniform) | 254 / 31.2<br>(—) | 369 / 45.8<br>(—) | 370 / 45.8<br>(—) | 369 / 45.6<br>(—) |
| `mathri_zeta_p0_nofma` | (1, 1+π/2] × (0, π/2] | —<br>(254 / 248) | —<br>(390 / 394) | —<br>(389 / 393) | —<br>(390 / 393) |
| | All (log-uniform) | —<br>(28.9 / 28.7) | —<br>(115 / 115) | —<br>(114 / 114) | —<br>(114 / 114) |
| `mathri_zeta_p0_nofma_x2` | (1, 1+π/2] × (0, π/2] | —<br>(355 / 169) | —<br>(504 / 250) | —<br>(506 / 251) | —<br>(504 / 249) |
| | All (log-uniform) | —<br>(75.7 / 33.7) | —<br>(181 / 87.5) | —<br>(181 / 87.9) | —<br>(180 / 87.6) |
| `mathri_zeta_p0_nofma_x4` | (1, 1+π/2] × (0, π/2] | —<br>(651 / 159) | —<br>(785 / 194) | —<br>(786 / 194) | —<br>(784 / 194) |
| | All (log-uniform) | —<br>(143 / 32.4) | —<br>(253 / 61.1) | —<br>(253 / 61.0) | —<br>(253 / 60.7) |
| `mathri_zeta_p0_nofma_x8` | (1, 1+π/2] × (0, π/2] | —<br>(1349 / 167) | —<br>(1476 / 184) | —<br>(1475 / 183) | —<br>(1475 / 184) |
| | All (log-uniform) | —<br>(270 / 33.0) | —<br>(390 / 48.1) | —<br>(391 / 48.1) | —<br>(390 / 48.0) |

## The binary32 program

`mathri_zetaf_p0` (`Mathri/Special/Zeta/F32/Fn.lean`) is within an ulp for every finite `s > 1` and `q > 0`, with no axiom
(`Mathri.Special.Zeta.F32.fn_spec`), with FMA and without. It works in binary64 and rounds once: with `σ = min(s, 256)` and
`x = q + 6`,

    q^-s + Σ_{n=1}^{5} (q+n)^-σ + x^(1-σ)·(1/(σ-1) + v(1/2 + a(B₂/2! + g₁(B₄/4! + … + g₅·B₁₂/12!))))
    v = 1/x,  a = σv,  gₖ = (a + (2k-1)v)(a + 2kv)

which is Euler and Maclaurin's formula from the sixth term on. There is no table but those of the logarithm and the
exponential of `powf` and `log2f`.

* The first power has the logarithm of `powf`, accurate relatively. Its result can be anything binary32 holds, or beyond.
* The others have a logarithm of the rounded binary64 `q + n`, accurate to `2^-43` absolutely (`dLog`). The bound
  `σ ≤ 256` keeps the error of the exponent small. For `s > 256` these terms are below `2^-180` wherever the first one does not
  overflow, and do not count.
* Every power is the square of `2^(t/2)`, with `t` cut to `[-300, 250]`, so that the core of `powf`'s exponential serves.

### Proof

* The remainder of the formula (`FloatLib.Numerics.abs_hasSum_rpow_sub_le`) is bounded relatively to the first term, for
  every `s` and `q` at once (`Mathri.Special.Zeta.rise_le`): with `m = 2k - 1` and `x = q + N`,

      s(s+1)…(s+m-1)·x^(-s-m) ≤ (m/N)^m·e^-k·q^-s.

  The product is at most `(s + k - 1)^m`, `y ≤ e^(y-1)` bounds its power, and `(q/x)^s ≤ e^(-sN/x)`. With `N = 6` and
  `k = 7` the remainder is below `2^-29` of the result.
* The corrections alternate. Their rounding errors are bounded by the sum of their magnitudes
  (`Mathri.Special.Zeta.App`), which the same inequality bounds.

## The binary64 program

`mathri_zeta_p0` (`Mathri/Special/Zeta/F64/Fn.lean`) is within an ulp for every finite `s > 1` and `q > 0`, with no axiom
(`Mathri.Special.Zeta.F64.fn_spec`), with FMA and without. Every power is a pair of doubles (`Mathri/Special/F64/PowPair.lean`:
the double-double logarithm of `pow_cr`, and the table of 256 powers of 2 of `pow_p0`), and its relative error is below
`2^-55` with the pair's rounding. There are three regions.

* **Near** (`q < 14` or `3q/8 < s`, `Mathri/Special/Zeta/F64/Near.lean`): `Σ_{n=0}^{6} (q+n)^-s`, then Euler and Maclaurin's
  formula from `x = q + 7` on with 13 corrections, in the nested form of the binary32 program. The high parts are added
  exactly (Fast2Sum), and the low parts apart. `q + n` is not a double: one splitting of `q` gives an `X` with `X + n` exact
  for each `n`, and the logarithm of `q + n` is that of `X + n` and a term `(q - X)/((X + n)·ln 2)`.
* **Far** (`Mathri/Special/Zeta/F64/Far.lean`): no direct term,
  `q^(1-s)·(1/(s-1) + v/2 + v·a(B₂/2! + …))` with one power.
* **Cold**, out of line (`Mathri/Special/Zeta/F64/Cold.lean`): where `s ≥ 2048`, `q` is subnormal, or `q^-s` is above
  `2^890`, the first term is the whole sum to `2^-72`, or everything is below `2^-1075`. The slow path of `mathri_pow_p0` gives
  it; `Mathri/Special/F64/PowNear.lean` proves that its result is within an ulp of any value that near to the power, at both ends
  of binary64 too.

For `q > 1` the sum is made at `2^256` times its value, and one last multiplication rounds it, also to a subnormal. Terms below
`2^-880` of that scale are zero.

### Proof

* The remainder, relatively to `q^-s` (near) and to `q^(1-s)/(s-1)` (far): `Mathri/Special/Zeta/F64/Bnd.lean`.
* The corrections, with their rounding errors relative to the first correction: `Mathri/Special/Zeta/F64/Corr.lean`.
* The sum before the last rounding is within `29/16` of `2^-55` of the result, relatively; the last rounding then stays within
  an ulp (`Mathri/Special/F64/BackAbs.lean`).

There is no `_cr` and no `_in`: they need a search of the hardest cases, which has not been made.

## Tests

`tests/ext_zeta.c` compares with the definition in MPFR, 40 and more terms and 30 corrections with 200 bits, scalar and
SPMD, over the domain, beside the pole, along the curves where `q^-s` leaves the format and where the programs change formula, and checks the special inputs
(`tools/check_ext.py`).
