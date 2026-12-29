# `mathri_betainc_regf_*`: the regularized incomplete beta function

`I_x(a, b) = (∫₀ˣ t^(a-1)·(1-t)^(b-1) dt)/B(a, b)` for finite positive `a` and `b` and `0 ≤ x ≤ 1`, with the arguments in the order
`a, b, x`, as in SciPy (`betainc`), Boost (`ibeta`) and Cephes (`incbet`). `1 - I_x(a, b) = I_(1-x)(b, a)`.

For a fixed `x`, `I_x` is the distribution function of a beta distribution, which tends to a point mass at 0 for `a → 0` or `b → ∞` and at 1
for `b → 0` or `a → ∞`. The ends are these limits, as in SciPy:

| | `x = ±0` | `0 < x < 1` | `x = 1` |
|---|---|---|---|
| `a`, `b` finite and positive | `+0` | | `1` |
| `a = ±0`, `b > 0` or `+∞`; `b = +∞`, `a` finite | `+0` | `1` | `1` |
| `b = ±0`, `a > 0` or `+∞`; `a = +∞`, `b` finite | `+0` | `+0` | `1` |

`a` and `b` both zero or both `+∞`, a negative `a`, `b` or `x`, `x > 1` and NaN give NaN, whatever the other arguments.

## Timings

Not measured yet.

## The binary32 program

`mathri_betainc_regf_p0` (`Mathri/Special/BetaincReg/F32/Fn.lean`) is within an ulp for all finite positive binary32 `a` and `b` and
`0 < x < 1`, subnormal arguments and results included, with no axiom (`Mathri.Special.BetaincReg.F32.fn_spec`). It computes in binary64 one
of `I_x(a, b)` and `I_(1-x)(b, a)`, and rounds it or `1` minus it. With `y = 1 - x`, `r = a + b`, `d = r·x - a` and
`D = x^a·y^b/B(a, b)`:

    a, b ≥ 8, 3|d| ≤ b·x + a·y    the uniform form
    otherwise, on the side chosen, with a and x for the parameter and the variable there
      a < 1 on the second side    I_y(b, a) = 1 - T·(1 + g), T = x^a/(a·B(a, b)), g = a·∑_{1≤k≤25} (1-b)(2-b)…(k-b)·x^k/(k!·(a+k))
      else                        I_x(a, b) = D·p/q, p/q the continued fraction of Didonato and Morris after 14 steps

* **The side.** For `a, b ≥ 8` it is the sign of `d`. With the smaller of `a` and `b` called `m`, and `z` the one of `x` and `y` that belongs
  to it, it is the sign of `z·(r+2) - (m+1)` for `1 ≤ m < 8` and of `z·max(r+2, 6) - 3` for `m < 1`. One comparison decides, after selects.
* **The uniform form** is `e^-E·(erfcx(√E)/2 ± S(c, m, w)·√(c/(2π)))`, `c = 1/a + 1/b`, `m = (b-a)/r`, `w = d/(b·x + a·y)`, for the smaller,
  about, of `I` and `1 - I`. `E = a·log(a/(r·x)) + b·log(b/(r·y))` is computed as `(d - a·log(1 + d/a)) + (-d - b·log(1 - d/b))`, each part by a
  series without cancellation. `S` is a polynomial of degree 5 in `c`, whose coefficients have degree 10 in `w` and up to 10 in `m`
  (`tools/gen_betainc.py`): one formula for all `a, b ≥ 8`, up to the largest binary32. `erfcx` is that of
  [`gamma_pf`](gammainc.md).
* **The fraction** is run by its recurrence, with one division a step and one at the end.
* **`D`** is one exponential times one square root and one quotient. Each of the three `Γ` in it is taken by Stirling's formula from 8 on,
  and by a table of `1/Γ(1+z)` below (polynomials of degree 11, `tools/gen_betainc_rg.py`). The large parts of the exponent go into the
  logarithms, as `a·log(r·x/a)`, and near `r·x = a` these are series in `d/a`. Where the exponent is below `-124`, the result is `0` or `1`.
* **The small form** has the factor `a` in `T - 1` and in `g`, so that `1 - T·(1+g)` is accurate as `a → 0`: `T - 1` comes from an `expm1`.
* `d` is exact but for a relative error: the products are exact in binary64, and their sum is by 2Sum.

The programs with and without FMA have one text, in which only the fraction and `S` use it. Both call the bodies of the FMA-free
`mathri_exp_p0` and `mathri_expm1_p0`. There is no `_cr` and no `_in`: they need a search of the hardest cases, which has not been made.
There is no binary64 version.

## The proof

Half an ulp is at least `2^-25` relatively, and rounding once leaves that much for everything before it. In units of `2^-30`, that is 32:

| | before the last rounding |
|---|---|
| the uniform form | 17.2 of the value computed; for `1 -` it, 24 |
| the fraction | 31 of `I`; for `1 - I`, 30.5 |
| the small form | 31 |

* **The regions cover everything** (`Cover.lean`, `F32/Side.lean`): `cover` bounds the cut fraction wherever the rule for the side chooses it,
  with a slack of `1/1024` in the rule. `side_ok` proves that the program's own rounded comparison stays within the slack for all finite positive
  `a` and `b` and all `0 < x < 1`, subnormal ones included, and `ker_ok` puts the paths together.
* **The fraction** (`Frac.lean` to `Tail.lean`): `D` times a convergent has a derivative in `x` that differs from the density by one term, relatively
  `c_n/q_n²`. The kernel bounds that on boxes of `(a, b)`, unbounded ones included, by the signs of the
  coefficients of polynomials. The approximation is within `2^-26·I`, and for `a ≥ 1` within `5/4·2^-26·(1 - I)`.
* **What `1 - V` loses** (`Loss.lean`): with the computed `V = I`, `1 - V` has the relative error of `V` times `V/(1-V)`. `1 - I ≥ D/(b·x)` for
  `a ≥ 1` gives `V/(1-V) ≤ 7` on all of the fraction's region, and less where the approximation is at its worst.
* **The uniform form** (`Unif.lean`) is within `2^-26` relatively for all real `a, b ≥ 8`. Nothing is taken from the theory of uniform expansions: the
  derivatives in `w` of both sides are compared, by a certificate for `S` (`UniSpec.lean`), and at `w = ±1/3` the fraction of 8 steps.
* **The small form** (`SmallErr.lean`): the series cut after 25 terms is within `2^-28·(1 - I)`, relative to the result.
* **Rounding** (`Grow.lean`, `F32/`): the errors of the recurrence of the fraction grow by at most `2^11`, which the kernel checks on the
  same boxes. For results near underflow the last rounding is still the only one to binary32, and its lemma (`rnd31`) covers subnormal results.

## Tests

`tests/ext_betainc_reg.c` compares with MPFR in the four rounding modes: `a` and `b` of every magnitude, `x` uniform, close to `0` and `1`,
within a few standard deviations of the mean, and on both sides of each step between the regions. The reference is the power
series, whose terms are positive, and for large `(a+b)·x` the integral itself by the tanh-sinh rule; the test compares the two with
each other first. The ends are compared bit for bit, and so are the SPMD versions of 4, 8 and 16 lanes with the scalar one.
