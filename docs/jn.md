# `mathri_jnf_*`, `mathri_ynf_*`: `J_n`, `Y_n` of an integer order

The Bessel functions of the first and the second kind, `J_n(x) = 1/π·∫₀^π cos(n·t - x·sin t) dt` and `Y_n(x)` for `x > 0`: the two solutions of
`x²y″ + xy′ + (x² - n²)y = 0` that oscillate for `x > n`, a quarter of a turn apart; below `n`, `J_n` falls to 0 and `Y_n` to `-∞`. The orders 0 and 1 have
functions of their own ([besselj.md](besselj.md)). These are in binary32 only, `float mathri_jnf_p0k(int n, float x)`, for every `int n`; the SPMD versions
take a vector of 32-bit integers, as many as there are lanes.

Names and conventions differ between libraries:

* The order comes first and is an `int`, as in POSIX, which has `jn` and `yn` in `double` only (XSI). `jnf` and `ynf` are extensions of glibc, musl and others. The C
  standard has none of them, C23 included.
* Mathri's order is an integer. SciPy's `jv` and `yv`, C++17's `cyl_bessel_j` and `cyl_neumann` and Boost's functions take a real order, called ν.
  The spherical functions `sph_bessel` and `sph_neumann` are others, `√(π/(2x))·J_(n+1/2)(x)` and the same of `Y`.
* A negative order: `J_(-n) = (-1)ⁿ·J_n` and `Y_(-n) = (-1)ⁿ·Y_n`, for the least `int` too. glibc 2.35 gives NaN for `jnf(INT_MIN, x)`.
* The zeros and infinities, beside glibc 2.35:

| | `±0` | `+∞` | `-∞` | `x < 0` |
|---|---|---|---|---|
| `J_0` | 1 | +0 | +0 | `J_0(-x)` |
| `J_n`, even `n ≠ 0` | +0 | +0 | +0 | `J_n(-x)` |
| `J_n`, odd `n > 0` | `±0` | +0 | -0 | `-J_n(-x)` |
| `J_n`, odd `n < 0` | `∓0` | -0 | +0 | `-J_n(-x)` |
| `Y_n`, but for an odd `n < 0` | `-∞` | +0 | NaN | NaN |
| `Y_n`, odd `n < 0` | `+∞` | +0 | NaN | NaN |

glibc gives the same at 0. At `+∞`, `ynf(-1, x)` is -0 there but `ynf(-3, x)` is +0; here both are +0. NaN gives NaN, for every order.

## Timings

Not measured yet.

## What they promise

`mathri_jnf_pNk(n, x)` and `mathri_ynf_pNk(n, x)` are within `2^N·(1 + κ)` ulp, `κ = |x·f′(x)/f(x)|`, for every `int n` and every finite `x` (`Y_n`: every finite
`x > 0`), subnormal results included, with FMA and without, and with no axiom but Lean's three (`Mathri/Special/BesselN/F32/P0K/Inst.lean`). In other words, the error is that of
the last rounding and of an error in `x` of the same relative size. `n` is exact and not in `κ`. An infinity is given only where the value, or that much more, is beyond the largest finite
one.

There is no `_pN`, as for the orders 0 and 1: next to a zero of the function `κ` grows, and nobody has searched how near a binary32 `x` comes to the zeros of all
the `2^31` orders. Below `x = n` there are no zeros, but `κ` is about `n` there for small `x`, because the functions are nearly multiples of `x^n` and `x^-n`.

## The programs

`Mathri/Special/BesselN/F32/Fn.lean`, in binary64, for `a = |x|` and `N = |n|`. No path has a loop: the time does not grow with the order.

| | where | form |
|---|---|---|
| 1 | `N < 2` | the programs of `j0f`, `j1f`, `y0f`, `y1f` |
| 2 | `a² - N² ≥ 64` and `(a² - N²)³ ≥ 100·N⁴` | `√(2u/π)·(P·cos θ + Q·sin θ)`, `u = 1/√(a² - N²)` |
| 3 | the rest of `N < 16` | a polynomial in `a²` for each order, times `a^N` or `a^-N` |
| 4 | `a < N` and `(N² - a²)³ ≥ 16·N⁴` | `√u·e^(∓η)·W`, `u = 1/√(N² - a²)`, `η = N·artanh(1/(N·u)) - 1/u` |
| 5 | about the turning point `a = N` | `N^(-1/3)` times a polynomial in `S = (a² - N²)·N^(-4/3)` and `q = N^(-2/3)` |

The tests between them are selects joined to one branch each.

**Oscillating (2).** `P`, `Q` are polynomials in `u` and `g = N²u³`, 16 cells of a table shared by both functions. The phase is `θ = a - Nπ/2 - π/4 + N·(2·atan t - t)`,
`t = N/(a + √(a² - N²))`. The table of `sinf` gives `a` as a 64-bit fraction of a turn; the quarter turns of `N`, the eighth, and the quarter between `J` and `Y` are integers added to
it exactly. The last term is reduced in binary64. Its error grows with `N`, but it is one of the phase, so `κ` covers it.

**Rows (3).** For `N` from 2 to 15. `Y_n` adds `(2/π)·log(a/2)·J_n` to its polynomial, from the row of `J_n`.

**Exponential (4).** `W` is a polynomial in `u` and `g`: one for `J_n`, 8 cells of `g` for `Y_n`. `η` is held at 200 at most, beyond which the result underflows or
overflows in the last rounding.

**Turning point (5).** `N^(-1/3)` comes from a table by the exponent and two more bits of `N`, and a polynomial. The polynomials in `S` and `q` have 4 cells of `S`
for `J_n` and 8 for `Y_n`.

One rounding to binary32 ends each program, and the sign follows from the parity of `n` and the signs of `n` and `x`.

## The proof

* **The forms for every order at once.** In the variables of each region Bessel's equation has polynomial coefficients in which `n` appears only through a bounded
  variable (`g`, or `q`). So one polynomial in two variables can serve all orders, and its residual in the equation is a polynomial too, bounded on
  the whole region by its Bernstein coefficients in exact integers (`Box.lean`, checked by the kernel).
* **From the residual to the error.** In the oscillating region an integral inequality along `x`, from infinity, turns the residual into an error of the pair
  `(P, Q)` (`Osc…`). About the turning point an energy estimate, `(μ·E)² + V²`, carries the error of value and derivative from the oscillating region to the left through 8 cells of `S`
  (`Trans…`, `Edge…`). Below it `Y_n`, which grows to the left, goes on from there, and `J_n` is
  compared with its form from `x = 0` on, with the constant fixed at the turning point (`Exp…`).
* **The rows** are Taylor's series of `J_n` and `Y_n`, with their rests (`F32/Rows…`).
* **The tables** of the programs are checked against those polynomials, or series, in the same way (`F32/…Cert.lean`), relative to `|f| + 2·|x·f′|`: where `f` has
  a zero, its derivative has none.
* The value before the last rounding is within `2^-26·(|f| + 2·|x·f′|)`, or tiny beside the least subnormal, or beyond the largest finite number with `f`
  (`F32/Spec.lean`).

`tools/gen_bessel_n_form.py` computes the polynomials of the turning point and below it, their certificates and the numbers of the error chains, and the tables
of (4); `tools/gen_bessel_n_osc.py`, `gen_bessel_n_rows.py` and `gen_bessel_n_trn.py` compute the tables of (2), (3) and (5) with their certificates.

## Tests

`tests/ext_besseln.c` compares with Sommerfeld's integral, `J_n + i·Y_n = 1/(πi)·∫ e^(x·sinh t - n·t) dt` from `-∞` to `∞ + πi`, summed by the trapezoidal rule in MPFR: it takes
the same time for every order, where MPFR's own `mpfr_yn` sums `n` terms. It is checked against `mpfr_jn` and `mpfr_yn` for small
orders first. The points, in the four rounding modes, scalar and SPMD, are those where the tables of each region have their largest errors, the borders of the
regions, the zeros of the functions, all rows, `n` = 0, ±1, the least and the largest `int`, and both ends of `x`.
