# `mathri_betainc_reg_invf_*` and `mathri_betaincc_reg_invf_*`: the inverses of the regularized incomplete beta function

`betainc_reg_inv(a, b, p)` is the `x` with `I_x(a, b) = p`, and `betaincc_reg_inv(a, b, q)` the one with `1 - I_x(a, b) = q`, for finite
`a, b > 0` and `0 < p, q < 1`; `I_x(a, b)` is that of [`betainc_reg`](betainc_reg.md), and the arguments keep its order. They are the quantiles
of the beta distribution from the lower and from the upper tail, and by a change of variables those of Student's `t`, of `F` and of the binomial
distribution. Both are needed: a `p` near 1 cannot say how small `q = 1 - p` is.

`betaincc_reg_inv(a, b, q) = 1 - betainc_reg_inv(b, a, q)`. A result near 1 is therefore only as fine as the floating-point numbers there; for a
small `1 - x` swap `a` and `b` and take the other function.

| | `betainc_reg_inv` | `betaincc_reg_inv` |
|---|---|---|
| `p = ±0`, finite `a, b > 0` | `+0` | `1` |
| `p = 1`, finite `a, b > 0` | `1` | `+0` |

An `a` or `b` that is not finite and positive, a `p` outside `[0, 1]` and NaN give NaN.

## Timings

Not measured yet.

| | promise | domain |
|---|---|---|
| `betainc_reg_invf`, `betaincc_reg_invf` | `_p0`: within an ulp | all of binary32, subnormal arguments and results included |

There is no `_cr` and no `_in`: they need a search of the hardest cases, which has not been made. There is no binary64 version.

## The names

* SciPy has the same order of the arguments: `betaincinv(a, b, y)` and `betainccinv(a, b, y)`. Cephes has only the first, `incbi(a, b, y)`.
* Boost calls them `ibeta_inv(a, b, p)` and `ibetac_inv(a, b, q)`, and can return `1 - x` too through a pointer. Its `ibeta_inva`, `ibeta_invb`
  and the like, which solve for `a` or `b`, are other functions.
* GSL has the quantiles of the distribution, `gsl_cdf_beta_Pinv(p, a, b)` and `gsl_cdf_beta_Qinv(q, a, b)`, with the probability first.

## The program

`mathri_betainc_reg_invf_p0` and `mathri_betaincc_reg_invf_p0` (`Mathri/Special/BetaincInv/F32/Fn.lean`) call one kernel with `p` and
`q = 1 - p`, one of them exact. It computes in binary64 and rounds once. There is one evaluation of `log I` and one step from it, and no iteration.

1. **The start.** `a ≤ b` by symmetry. Rational functions of three variables, with binary32 coefficients:
   * for `a ≥ 2` and `b ≥ 8`, in the upper tail (or, for `a ≥ 8`, the smaller tail): `log((x/(1-x))·(b/a))` from the normal quantile of the tail;
   * else from the first term of the series of `I` (`x ≈ (p·a·B(a, b))^(1/a)`), or from `-log q` in the upper tail of a small `a`.

   A start is good to `2^-5` or so of the distance over which `log I` bends.
2. **`log I` and its slope there**, by the parts of [`betainc_regf`](betainc_reg.md), each changed to give the logarithm of `p/I`:
   * the uniform form for `a, b ≥ 8` near the mean, at the start itself;
   * else at the binary32 `z ≤ 1/2` nearest to the smaller of `x` and `1 - x`, so that `(a+b)·z - a` is exact: the series for a first parameter
     below 2, on the side chosen, and the continued fraction above. The 25 terms of the series are added as a tree of quotients with one
     division. `log(p/I)/a` never forms `x^a`, so that nothing underflows for a small or a large `a`.
3. **The step** in `t = log(x/(1-x))`. With `f = log I`, `g = f'`, `n = a(1-x) - b·x`, `h = n - g` and `m = (a+b)·x·(1-x)`,

       f″ = g·h,   g′ = g·h,   h′ = -m - g·h,   m′ = m·(1 - 2x),

   so that every derivative of `f` is a polynomial in what is known. Two terms of the reversed series and one Newton step on Taylor's
   polynomial give a step of order 5. `x` and `1 - x` follow from `e^d - 1`, so that both are good in proportion.
4. **The check.** The step is taken if `|d|`, `g|d|`, `|h||d|` and `m·d²` are within one of two windows and the Newton step's residual is small. There
   the sixth derivative of `f` is bounded, and so is the error of the step. Otherwise (fewer than one call in a thousand, on log-uniform `a` and `b`)
   the smaller of `x` and `1 - x` is found by a bisection of the binary32 numbers and the middles between them, 32 evaluations.

* The kernel's conditions are combined as words and choose by selects. The branches that remain are those between the forms.
* A root below the least subnormal number, or above `1` minus it, is recognized by the sign of the step at `z = 2^-149`.
* The function has 23 KB of code and tables on AArch64, of which 3.3 KB are tables; the two share all but 0.5 KB.
* There is a program with FMA and one without.

`tools/gen_betaincinv.py` writes the coefficients of the starts, and with `fit` computes them.

## The proof

`Mathri.Special.BetaincInv.F32.fn_spec`, with no axiom. The value before the last rounding is within `2^-25` or so relatively of `x`, and that
rounding gives one of the two neighbours.

* **There is one `x`**: `I_x(a, b)` rises from 0 to 1.
* **Nothing is assumed of the start** (`core_ok`). Whatever number it is, the check decides, and both paths are proved. A wrong coefficient there
  could only make the function slow.
* **The step** (`Env.lean`, `Rem.lean`, `Step.lean`, `Newton.lean`). The four equations above are all that is used of `I`. From the
  sizes of `g`, `h` and `m` at the point, which the check knows, they bound the three on the interval of the step (`1/g` has
  the derivative `1 - n/g`), and with them the sixth derivative of `f`. The residual of the Newton step then gives the distance of the root.
* **An error of `log I` moves the root** by that error over `g` (`Slope.lean`, `FarR.lean`, `Near.lean`). Each form has its own bound of `1/g` on the
  side on which it is used; without the rule for the side there is none.
* **The forms** carry over the proofs of `betainc_regf`: the truncation of the series and of the fraction, Stirling's series and the uniform
  polynomial. New are the logarithms, the series as a tree (`STree.lean`), and the points: `z` of 25 bits in the slow path, and
  one that is no binary32 number in the uniform form.
* **Rounding errors in the step** are bounded by the kernel from a list of the operations (`Sc.lean`), in the scale of the step itself, since a
  tiny step must keep its relative accuracy.
* **The slow path** (`Cold.lean`) needs the sign of `p - I_z(a, b)` only: it is right unless the root is within `1.45·2^-26` of `z`
  relatively (`res_ok`), and then either neighbour is within an ulp.

## Tests

`tests/ext_betaincinv.c` compares with MPFR in the four rounding modes. It does not invert anything: the result `y` is within an ulp if `I` at
`y` less an ulp and at `y` plus one are on the two sides of `p`. The arguments are of every magnitude, near the bounds between the forms, with `p` in
both tails and near the mean, and images of binary32 `x`. In round-to-nearest 6 of some 550,000 results are farther than 0.505 ulp from the
root. The SPMD versions of 4, 8 and 16 lanes are compared with the scalar one bit for bit.
