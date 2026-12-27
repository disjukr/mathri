# `mathri_c*_peN`, `_pnN`, `_pnNk`: complex functions

`mathri_complex.h` declares the complex versions of the real functions under their ISO C names: those of `<complex.h>`, and the names C23 reserves for it (7.33.1). A value is a `float _Complex` or a `double _Complex`; the header is C99, not C++.

The least `N` each has (every larger one exists as well), with its timing as in the README, latency / throughput in core cycles of an Apple M4 on typical inputs, beside the best of the libraries, each marked by the library it comes from: ᵃ Apple's libm, ᵍ glibc, ᵐ musl, ˢ GSL (binary64 only) and ᵏ Cephes. [timings.md](timings.md) says how they were measured, and [complex-timings.md](complex-timings.md) has all of them.

<!-- table: tools/complex_table.py -->
| Function | Best libm (`f`) | binary32 (`f`) | Best libm | binary64 |
|---|---|---|---|---|
| `cacos` | 111ᵃ / 45.3ᵃ | `_pe0`: 164 / 78.4 | 186ˢ / 128ˢ | `_pe4`: 157 / 75.9 |
| `cacosh` | 112ᵃ / 36.4ᵃ | `_pe0`: 162 / 78.1 | 203ᵃ / 144ˢ | `_pe4`: 157 / 75.6 |
| `cacospi` | — | `_pe0`: 168 / 79.7 | — | `_pe4`: 161 / 76.3 |
| `casin` | 123ᵃ / 56.7ᵃ | `_pe0`: 170 / 82.4 | 177ˢ / 117ˢ | `_pe4`: 161 / 76.5 |
| `casinh` | 120ᵃ / 58.5ᵃ | `_pe0`: 170 / 81.9 | 200ˢ / 138ˢ | `_pe4`: 160 / 76.4 |
| `casinpi` | — | `_pe0`: 174 / 83.4 | — | `_pe4`: 165 / 76.5 |
| `catan` | 105ᵃ / 52.8ᵃ | `_pe0`: 88.7 / 38.5 | 137ᵐ / 79.8ᵐ | `_pe4`: 96.7 / 53.7 |
| `catanh` | 99.1ᵃ / 45.3ᵃ | `_pe0`: 91.0 / 38.5 | 136ᵐ / 78.1ᵐ | `_pe4`: 86.6 / 41.6 |
| `catanpi` | — | `_pe0`: 92.0 / 38.9 | — | `_pe4`: 101 / 54.3 |
| `ccompoundn` | — | `_pn0k`: 152 / 93.4 | — | `_pn5k`: 147 / 92.8 |
| `ccos` | 116ᵃ / 43.3ᵃ | `_pe0`: 68.7 / 44.1 | 89.4ˢ / 44.4ᵃ | `_pe3`: 61.0 / 43.5 |
| `ccosh` | 115ᵃ / 44.1ᵃ | `_pe0`: 68.8 / 43.6 | 88.9ˢ / 44.4ᵃ | `_pe3`: 61.5 / 43.6 |
| `ccospi` | — | `_pe0`: 94.3 / 60.1 | — | `_pe4`: 91.4 / 62.6 |
| `cexp` | 59.1ᵐ / 31.8ᵍ | `_pe0`: 60.0 / 30.7 | 85.2ᵐ / 44.0ᵍ | `_pe3`: 64.5 / 30.5 |
| `cexp10` | — | `_pe0`: 107 / 47.3 | — | `_pe3`: 110 / 47.4 |
| `cexp10m1` | — | `_pn0`: 130 / 83.0 | — | `_pn4`: 125 / 83.4 |
| `cexp2` | — | `_pe0`: 107 / 45.2 | — | `_pe3`: 108 / 45.3 |
| `cexp2m1` | — | `_pn0`: 120 / 60.8 | — | `_pn4`: 115 / 59.7 |
| `cexpm1` | — | `_pn0`: 65.8 / 40.3 | — | `_pn3`: 72.3 / 42.4 |
| `clog` | 106ᵃ / 53.3ᵃ | `_pe0`: 82.5 / 41.5 | 138ᵐ / 98.7ᵐ | `_pe3`: 102 / 62.8 |
| `clog10` | 145ᵍ / 112ᵍ | `_pe0`: 85.8 / 42.7 | 146ˢ / 109ˢ | `_pe3`: 106 / 62.6 |
| `clog10p1` | — | `_pe0`: 87.1 / 43.5 | — | `_pe3`: 106 / 61.8 |
| `clog1p` | — | `_pe0`: 83.3 / 42.2 | — | `_pe3`: 109 / 60.7 |
| `clog2` | — | `_pe0`: 85.8 / 42.4 | — | `_pe3`: 106 / 61.4 |
| `clog2p1` | — | `_pe0`: 87.1 / 43.6 | — | `_pe3`: 106 / 61.3 |
| `clogp1` (= `clog1p`) | — | `_pe0`: 82.9 / 42.7 | — | `_pe3`: 108 / 59.6 |
| `cpow` | 201ᵐ / 149ᵃᵍ | `_pn0k`: 177 / 106 | 233ˢ / 195ˢ | `_pn5k`: 171 / 105 |
| `cpown` | — | `_pn0k`: 136 / 87.9 | — | `_pn5k`: 124 / 86.9 |
| `cpowr` | — | `_pn0k`: 176 / 105 | — | `_pn5k`: 171 / 105 |
| `crootn` | — | `_pe0`: 110 / 55.8 | — | `_pe4`: 152 / 114 |
| `crsqrt` | — | `_pe0`: 105 / 18.5 | — | `_pe3`: 119 / 36.2 |
| `csin` | 119ᵃ / 42.6ᵃ | `_pe0`: 69.8 / 44.1 | 88.6ˢ / 43.8ᵃ | `_pe3`: 61.1 / 43.4 |
| `csinh` | 114ᵃ / 42.7ᵃ | `_pe0`: 70.1 / 44.2 | 87.6ˢ / 43.5ᵃ | `_pe3`: 61.1 / 43.3 |
| `csinpi` | — | `_pe0`: 87.6 / 59.7 | — | `_pe4`: 89.2 / 62.5 |
| `csqrt` | 48.1ᵃ / 8.2ᵃ | `_pe0`: 86.9 / 15.1 | 56.1ᵃ / 7.3ᵃ | `_pe2`: 107 / 27.5 |
| `ctan` | 124ᵃ / 37.7ᵃ | `_pe0`: 80.6 / 46.6 | 123ᵃ / 39.6ᵃ | `_pe4`: 73.8 / 46.6 |
| `ctanh` | 119ᵃ / 36.6ᵃ | `_pe0`: 80.1 / 46.8 | 118ᵃ / 37.8ᵃ | `_pe4`: 74.0 / 46.8 |
| `ctanpi` | — | `_pe0`: 97.6 / 58.5 | — | `_pe5`: 100 / 64.0 |
| `ctgamma` | 726ᵏ / 650ᵏ | `_pn0k`: 286 / 191 | 1042ᵏ / 991ᵏ | `_pn8k`: 282 / 189 |
<!-- end -->

`crootn(z, n)` takes an `int64_t n`, as `rootn` does.

## Accuracy

The suffix of a name says how its error is measured, and is never the `_pN` of the real functions. Each function has one kind. With *v* the exact value:

* `_peN` ("each"): the real part is within 2<sup>N</sup> ulp of the real part of *v*, in ulps of that part, and so is the imaginary part, as in [GNU MPC](https://www.multiprecision.org/mpc/). A part that nearly cancels is as accurate as any other.
* `_pnN` ("norm"): each part is within 2<sup>N</sup> ulp(|*v*|). A part much smaller than |*v*| may have no correct digit.
* `_pnNk`: each part is within 2<sup>N</sup>(1 + κ) ulp(|*v*|), κ a condition of the function given below.

Where a value that near would be beyond the largest finite one, the part may be an infinity.

MPC rounds the two parts in two modes. Here there is one, the current rounding mode, for both. The bounds hold in every mode; the programs compute in round-to-nearest and restore the mode.

There is no `_cr`. Its proof would need the inputs whose real or imaginary part lies nearest to a rounding boundary, over pairs of arguments: 2<sup>64</sup> of them in binary32, and no published search covers any of these functions.

### In ulps of the modulus

In some functions a part can cancel to nearly nothing, and how near is not known: a bound in ulps of that part needs a lower bound over all arguments, as a correctly rounded function does.

* `cexpm1`, `cexp2m1`, `cexp10m1` (`_pnN`): the real part `e^x cos y - 1` cancels near the curve where it is 0. The bound holds near the zeros `2kπi`, too.
* `cpow`, `cpowr`, `cpown`, `ccompoundn` (`_pnNk`): *v* = exp(*w* log *z*), and an error in *w* log *z* is multiplied by its size. κ = |*w*| |log *z*|, with *n* for *w* in `cpown` and `ccompoundn` and 1 + *z* for *z* in `ccompoundn`. In binary32 the proved bound is better than the name says: 2<sup>N</sup> + 2<sup>-20</sup>κ. Nothing is promised of κ > 2<sup>40</sup>. ISO C (G.6.4.1) allows `cpow` to be `cexp(w * clog(z))`, which has such errors.
* `ctgamma` (`_pnNk`): the parts of Γ cancel along curves, but Γ has no zeros. It is the exponential of about *z* log *z*, so κ = |*z*| |log *z*|, with the bounds of the powers. On the real axis its real part is `mathri_tgamma_cr`.

### What is missing

* `cerf`, `cerfc`: they have infinitely many complex zeros, and near one the modulus cancels as a part does. For `clgamma` such zeros are not excluded.

Every family's promise is in its `Spec.lean` under `Mathri/Complex/`, stated by `CClose32` and `CClose64` of `Mathri/Complex/Basic.lean`, or `NClose32` and `NClose64` of `Mathri/Complex/Norm.lean`.

## Special values

Infinities, NaNs and signed zeros follow ISO C23, Annex G, and are proved parts of each promise. Where Annex G leaves a sign or a part open, the program's choice is not promised. A function Annex G does not name follows the one it is defined by: `csin(z)` is `-i csinh(iz)`, `clog2` and `clog10` follow `clog`, `cexp2` and `cexp10` follow `cexp`. `crootn` takes the limits of `exp(clog(z)/n)` at the infinities; `crootn(0, n)` is `+∞` with *divide-by-zero* for `n < 0`, and `crootn(z, 0)` is NaN with *invalid*.

The flags are unspecified, as for the real functions. *Invalid* and *divide-by-zero* are nevertheless raised where Annex G asks for them, which `tools/check_complex.py` tests; no theorem covers the flags.

## Programs

A complex program calls the correctly rounded binary64 real functions (`mathri_exp_cr`, `mathri_sin_cr`, …) and combines their results. Its proof uses only what those promise, so it holds for whatever certified program runs behind their names, with FMA or without: there is one C text for both. The table-maker's-dilemma axioms of the real functions are the only ones below the theorems.

* In binary32 the parts are computed in binary64 and rounded once, which leaves an error barely above half an ulp.
* In binary64 the errors of the real functions and of the few operations that join them add up to the bounds in the table.

There are no vector versions.

## Building

`MathriEmitComplex.lean` prints `c/mathri_complex.h` and `c/complex/` from `Mathri/Complex/Registry.lean`. It calls the real functions by name and does not look into their bodies; `mathri_tgamma_cr`'s, which the interpreter takes too long to build, is replaced by a trivial one at run time (`tgammaName` in `Mathri/Complex/Inst.lean`):

```sh
lake build Mathri.Complex.Inst Mathri.Complex.Registry
lake env lean --run MathriEmitComplex.lean c
tools/complex_table.py               # the page of the timings, without them
tools/doc_tables.py                  # its timings and the table above
tools/check_complex.py --rm          # against mpmath (accuracy) and libm (special values)
```
