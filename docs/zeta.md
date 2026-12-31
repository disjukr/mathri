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

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#zetaf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/zetaf.ryzen-9700x.svg" alt="zetaf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#zetaf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/zetaf.apple-m4.svg" alt="zetaf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#zeta"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/zeta.ryzen-9700x.svg" alt="zeta on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#zeta"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/zeta.apple-m4.svg" alt="zeta on Apple M4" width="49%"></a>
</p>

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
