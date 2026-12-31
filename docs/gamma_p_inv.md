# `mathri_gamma_p_invf_*` and `mathri_gamma_q_invf_*`: the inverses of the regularized incomplete gamma functions

`gamma_p_inv(a, p)` is the `x > 0` with `P(a, x) = p`, and `gamma_q_inv(a, q)` the one with `Q(a, x) = q`, for finite `a > 0` and
`0 < p, q < 1`; `P` and `Q = 1 - P` are those of [`gamma_p` and `gamma_q`](gammainc.md), and `a` comes first. They are the quantiles of the gamma
distribution with shape `a` and scale 1 (and, with `a = k/2` and twice the result, of the chi-squared distribution with `k` degrees of
freedom), from the lower and from the upper tail. Both are needed: a `p` near 1 cannot say how small `q = 1 - p` is.

| | `gamma_p_inv` | `gamma_q_inv` |
|---|---|---|
| `p = ±0`, finite `a > 0` | `+0` | `+∞` |
| `p = 1`, finite `a > 0` | `+∞` | `+0` |

An `a` that is not finite and positive, a `p` outside `[0, 1]` and NaN give NaN.

## Timings

Not measured yet.

| | promise | domain |
|---|---|---|
| `gamma_p_invf`, `gamma_q_invf` | `_p0`: within an ulp | all of binary32, subnormal arguments and results included |

There is no `_cr` and no `_in`: they need a search of the hardest cases, which has not been made. There is no binary64 version.

## The names

* Boost has the same names and the same order of the arguments (`gamma_p_inv(a, p)`, `gamma_q_inv(a, q)`); its `gamma_p_inva` and `gamma_q_inva`,
  which solve for `a`, are other functions. SciPy calls them `gammaincinv` and `gammainccinv`.
* Cephes has only `igami(a, q)`, which is `gamma_q_inv`: its second argument is the upper tail.
* GSL has the quantiles of the distribution, `gsl_cdf_gamma_Pinv(p, a, b)` and `gsl_cdf_gamma_Qinv(q, a, b)`, with the probability first and a
  scale `b`, by which the result is multiplied.

## The program

`mathri_gamma_p_invf_p0` and `mathri_gamma_q_invf_p0` (`Mathri/Special/GammaIncInv/F32/Fn.lean`) are one text. They compute in binary64 and round once.
Neither evaluates `P` or `Q`, and nothing is iterated: on each part of the domain `x` is a rational function `R` of two variables. With both
of `P` and `Q`, one of which is the argument and the other `1` minus it:

    P ≥ Q, a ≥ 1                    x = a·R(z/√a, 1/a),       Q = Φ(-z)
    P < Q, a ≥ 16                   x = a·R(z/√a, 1/a)⁴,      P = Φ(z)
    a < 1, Q < Γ(a, a+1)/Γ(a)       x = R(y, a),              y = -log Γ(a, x) = -log(Q/a) - log Γ(a+1)
    otherwise                       x = b·R(b/(a+1), a),      b = (P·Γ(a+1))^(1/a)

* In the first two `x/a` is a smooth function of `z/√a` and `1/a` down to `1/a = 0`, so that one formula serves every large `a`, up to the largest
  binary32. `z` is a rational function of `√(-log Q)` or `√(-log P)`. The fourth power keeps `R` away from zero in the far lower tail.
* `b` is what the first term of the power series of `P` gives for `x`. `b/(a+1)` stays below `0.46`.
* The bound of the third case is a polynomial of degree 2 in `a` times `a`; both of the formulas beside it hold for some way beyond it, so that
  it need not be exact.
* There are 11 rows of coefficients, all of the same shape: numerators with 35 coefficients, of degree 7 in the first variable and 4 in the
  second, denominators with 20, of degrees 5 and 3. One function evaluates them (`mathri_gammaincinvf_ratio`). `log Γ(a+1)/a` is a polynomial of
  degree 11 on each of six intervals of `a`. All of it is one table of 8 KB.
* `log P` where `P` is given as `1` minus the argument: what the rounding of the difference lost is added to the logarithm,
  `(1 - P - Q)/P`. For a small `a` it is multiplied by a large `1/a`.
* A call has one branch that depends on the arguments between the two functions out of line (the first two formulas and the last two), and one more
  for `a < 1`. The rows are chosen by selects.
* `exp` and `log` are the bodies of FMA-free `_p0` programs of binary64. The program has no FMA, so that both ladders run it.

`tools/gen_gammaincinv.py` writes the coefficients, and with `fit` computes them.

## The proof

`Mathri.Special.GammaIncInv.F32.fn_spec`, with no axiom. The value before the last rounding is within `2^-26` relatively of `x`, and that
rounding gives one of the two neighbours. Most of the `2^-26` is the error of the rationals, `57/2^32` of `64/2^32` at worst.

* **There is one `x`** (`Exist.lean`): `P(a, ·)` rises from 0 to 1.
* **Polynomials near the inverse.** For each formula there is a polynomial in two variables on each of some pieces of the domain, more accurate than
  the rational. That it is near the inverse is not shown by evaluating `P`, but by a differential equation. If `X(s)` is such a
  polynomial, `P(a, X(s))` has the derivative `density(X)·X'`, and with the true inverse this would be the derivative of the simple
  function of `s` that `P` is (`s^a`, `e^-y` or `Φ(z)`). `Ψ`, the logarithm of the quotient of the two, is `0` for the inverse. Its own
  derivative is a rational function of `s`, `a`, `X`, `X'` and `X''`, in which no transcendental function is left. The kernel expands it with
  integers and bounds it by its coefficients in a Chebyshev basis, for all `a` of an interval at once. From a point where `Ψ` is known the bound
  goes over all the pieces.
* **The point where `Ψ` is known** is `b = 0` in the last formula, where `Ψ = 0`. In the third it is the far end of `y`, where only a
  rough bound is needed, as an error at one `y` counts for less and less towards smaller ones. In the first two it is `z = 0`: there `Ψ` is a
  function of `1/a` alone, bounded with Stirling's series for `Γ(a)`.
* **From `Ψ` to `x`.** `P(a, X)` is as near relatively to what it should be as `e^Ψ` is to 1. In the first two formulas the true `x`
  lies between the values of `X` a little to the left and to the right in `z` (`UInv.lean`), so that the density of `P`, which changes fast for a
  large `a`, does not come in.
* **The rationals** are compared with the polynomials on boxes that are halved until lower bounds of the denominators and an upper bound of
  the difference are enough (`RatCmp.lean`, `UCmp.lean`, `TCmp.lean`).
* **Rounding**: numerators and denominators are not small against the sum of the magnitudes of their terms (`Sq.lean`), which bounds the
  relative error of their evaluation. The errors of the arguments of the rationals go through the inverse itself, whose slopes are known.
* **The result does not overflow** by more than rounding allows: by Chernoff's bound of `Q`, `x` is not above the largest binary32 by more than
  `2^-30` relatively (`Over.lean`).

The certificates are checked by the kernel (`decide +kernel`). `tools/gen_gammaincinv_low.py`, `_t.py` and `_u.py` write the polynomials and their
certificates, `_cmp.py` and `_sq.py` those of the rationals.

## Tests

`tests/ext_gammaincinv.c` compares with MPFR in the four rounding modes: on random pairs of every magnitude, on each row of coefficients, with
`p` down to the least subnormal number and up to the largest below 1, and near the bounds between the formulas. The reference solves
`P(a, x) = p` by Newton's method with the same `P` and `Q` as the test of [`gamma_p`](gammainc.md). The SPMD versions of 4, 8 and 16 lanes are
compared with the scalar one bit for bit.
