# `mathri_c*_peN`, `_pnN`, `_pnNk`: complex functions

`mathri_complex.h` declares the complex versions of the real functions under their ISO C names: those of `<complex.h>`, and the names C23 reserves for it (7.33.1). A value is a `float _Complex` or a `double _Complex`; the header is C99, not C++.

The least `N` each has (every larger one exists as well), with its timing as in the README, latency / throughput in core cycles of an Apple M4 on typical inputs, beside the best of the libraries, each marked by the library it comes from: ᵃ Apple's libm, ᵍ glibc, ᵐ musl, ˢ GSL (binary64 only) and ᵏ Cephes. [timings.md](timings.md) says how they were measured, and [complex-timings.md](complex-timings.md) has all of them.

<!-- table: tools/complex_table.py -->
| Function | Best libm (`f`) | binary32 (`f`) | Best libm | binary64 |
|---|---|---|---|---|
| `cacos` | 111ᵃ / 45.3ᵃ | `_pe0`: 163 / 78.0 | 186ˢ / 128ˢ | `_pe4`: 157 / 74.8 |
| `cacosh` | 112ᵃ / 36.4ᵃ | `_pe0`: 163 / 78.0 | 203ᵃ / 144ˢ | `_pe4`: 156 / 74.6 |
| `cacospi` | — | `_pe0`: 168 / 79.5 | — | `_pe4`: 161 / 75.6 |
| `casin` | 123ᵃ / 56.7ᵃ | `_pe0`: 171 / 81.4 | 177ˢ / 117ˢ | `_pe4`: 161 / 75.6 |
| `casinh` | 120ᵃ / 58.5ᵃ | `_pe0`: 170 / 80.9 | 200ˢ / 138ˢ | `_pe4`: 161 / 75.3 |
| `casinpi` | — | `_pe0`: 174 / 82.1 | — | `_pe4`: 163 / 76.3 |
| `catan` | 105ᵃ / 52.8ᵃ | `_pe0`: 88.7 / 38.3 | 137ᵐ / 79.8ᵐ | `_pe4`: 96.9 / 52.5 |
| `catanh` | 99.1ᵃ / 45.3ᵃ | `_pe0`: 90.5 / 38.5 | 136ᵐ / 78.1ᵐ | `_pe4`: 86.5 / 41.2 |
| `catanpi` | — | `_pe0`: 91.7 / 37.8 | — | `_pe4`: 100 / 53.0 |
| `ccompoundn` | — | `_pn0k`: 145 / 90.8 | — | `_pn5k`: 141 / 91.7 |
| `ccos` | 116ᵃ / 43.3ᵃ | `_pe0`: 69.1 / 44.0 | 89.4ˢ / 44.4ᵃ | `_pe3`: 62.6 / 43.2 |
| `ccosh` | 115ᵃ / 44.1ᵃ | `_pe0`: 68.8 / 43.5 | 88.9ˢ / 44.4ᵃ | `_pe3`: 62.4 / 43.1 |
| `ccospi` | — | `_pe0`: 94.9 / 59.0 | — | `_pe4`: 91.9 / 62.4 |
| `cexp` | 59.1ᵐ / 31.8ᵍ | `_pe0`: 60.1 / 29.9 | 85.2ᵐ / 44.0ᵍ | `_pe3`: 53.8 / 29.1 |
| `cexp10` | — | `_pe0`: 108 / 43.2 | — | `_pe3`: 107 / 43.1 |
| `cexp10m1` | — | `_pn0`: 127 / 78.9 | — | `_pn4`: 122 / 77.8 |
| `cexp2` | — | `_pe0`: 107 / 42.0 | — | `_pe3`: 107 / 42.2 |
| `cexp2m1` | — | `_pn0`: 117 / 58.5 | — | `_pn4`: 111 / 57.1 |
| `cexpm1` | — | `_pn0`: 65.1 / 40.2 | — | `_pn3`: 58.9 / 40.1 |
| `clog` | 106ᵃ / 53.3ᵃ | `_pe0`: 82.5 / 41.0 | 138ᵐ / 98.7ᵐ | `_pe3`: 102 / 62.5 |
| `clog10` | 145ᵍ / 112ᵍ | `_pe0`: 85.8 / 42.3 | 146ˢ / 109ˢ | `_pe3`: 106 / 61.9 |
| `clog10p1` | — | `_pe0`: 86.9 / 43.4 | — | `_pe3`: 106 / 61.1 |
| `clog1p` | — | `_pe0`: 83.2 / 41.4 | — | `_pe3`: 110 / 58.9 |
| `clog2` | — | `_pe0`: 85.7 / 41.8 | — | `_pe3`: 106 / 61.0 |
| `clog2p1` | — | `_pe0`: 86.9 / 42.4 | — | `_pe3`: 106 / 61.2 |
| `clogp1` (= `clog1p`) | — | `_pe0`: 82.9 / 42.3 | — | `_pe3`: 110 / 59.5 |
| `cpow` | 201ᵐ / 149ᵃᵍ | `_pn0k`: 168 / 105 | 233ˢ / 195ˢ | `_pn5k`: 163 / 104 |
| `cpown` | — | `_pn0k`: 129 / 85.2 | — | `_pn5k`: 126 / 86.4 |
| `cpowr` | — | `_pn0k`: 169 / 106 | — | `_pn5k`: 164 / 105 |
| `crootn` | — | `_pe0`: 104 / 53.9 | — | `_pe4`: 153 / 113 |
| `crsqrt` | — | `_pe0`: 105 / 18.4 | — | `_pe3`: 119 / 35.1 |
| `csin` | 119ᵃ / 42.6ᵃ | `_pe0`: 69.9 / 44.0 | 88.6ˢ / 43.8ᵃ | `_pe3`: 62.8 / 42.9 |
| `csinh` | 114ᵃ / 42.7ᵃ | `_pe0`: 70.0 / 44.0 | 87.6ˢ / 43.5ᵃ | `_pe3`: 62.7 / 43.2 |
| `csinpi` | — | `_pe0`: 88.0 / 59.4 | — | `_pe4`: 90.0 / 62.3 |
| `csqrt` | 48.1ᵃ / 8.2ᵃ | `_pe0`: 86.7 / 15.1 | 56.1ᵃ / 7.3ᵃ | `_pe2`: 64.2 / 8.6 |
| `ctan` | 124ᵃ / 37.7ᵃ | `_pe0`: 81.6 / 46.3 | 123ᵃ / 39.6ᵃ | `_pe4`: 71.6 / 37.1 |
| `ctanh` | 119ᵃ / 36.6ᵃ | `_pe0`: 81.5 / 46.5 | 118ᵃ / 37.8ᵃ | `_pe4`: 71.9 / 36.8 |
| `ctanpi` | — | `_pe0`: 98.2 / 57.5 | — | `_pe5`: 101 / 64.3 |
| `ctgamma` | 726ᵏ / 650ᵏ | `_pn0k`: 280 / 186 | 1042ᵏ / 991ᵏ | `_pn8k`: 277 / 184 |
<!-- end -->

`crootn(z, n)` takes an `int64_t n`, as `rootn` does.

## Accuracy

The suffix of a name says how its error is measured, and is never the `_pN` of the real functions. Each function has one kind. With *v* the exact value:

* `_peN` ("each"): the real part is within 2<sup>N</sup> ulp of the real part of *v*, in ulps of that part, and so is the imaginary part, as in [GNU MPC](https://www.multiprecision.org/mpc/). A part that nearly cancels is as accurate as any other.
* `_pnN` ("norm"): each part is within 2<sup>N</sup> ulp(|*v*|). A part much smaller than |*v*| may have no correct digit.
* `_pnNk`: each part is within 2<sup>N</sup>(1 + κ) ulp(|*v*|), κ a condition of the function given below.

Where a value that near would be beyond the largest finite one, the part may be an infinity.

MPC rounds the two parts in two modes. Here there is one, the current rounding mode, for both. The bounds hold in every mode. Outside round-to-nearest `csqrt`, `cexp`, `csin`, `ccos`, `csinh` and `ccosh` in both formats, and the binary64 `ctan`, `ctanh`, `casin`, `cacos`, `casinh`, `cacosh`, `catan` and `catanh`, compute in the caller's mode (`alts` in [`Mathri/Complex/Registry.lean`](../Mathri/Complex/Registry.lean)), with FMA or without; the other functions compute in round-to-nearest and restore the mode. Some arguments of the former do so too: in binary64, those of `cexp`, `csin`, `ccos`, `csinh` and `ccosh` for which the argument `t` of the exponential has `709 < |t| ≤ 1500`, those of `ctan` and `ctanh` with `|t| ≥ 2^1022`, and those the programs of the six inverse functions leave undecided.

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

`cexp` (and with it the powers, `ccompoundn` and `ctgamma`), `csinh`, `ccosh`, `csin` and `ccos` in binary64 and round-to-nearest need `sin y` and `cos y` of one argument only to a relative 2<sup>-52</sup> there. They take both from one faithful program (`Mathri.Complex.cisE`): the short kernel of `mathri_sincos_p0` (`Mathri/Sin/F64/P0/SinCos`), printed into the file of the function, one version with FMA and one without under `#if MATHRI_FMA`; outside its range it calls `mathri_sin_p0` and `mathri_cos_p0`, and for `|y| < 2^-27` the values are `y` and 1. Their arms for large `x` and their special values keep the correctly rounded `sin` and `cos`.

* In binary32 the parts are computed in binary64 and rounded once, which leaves an error barely above half an ulp.
* In binary64 the errors of the real functions and of the few operations that join them add up to the bounds in the table.

There are no vector versions.

## Building

`MathriEmitComplex.lean` prints `c/mathri_complex.h` and `c/complex/` from `Mathri/Complex/Registry.lean`. A table that the real library has too (`Mathri/Registry/Tables.lean`) is read from `c/table/`, so run `mathri-emit` first. It calls the real functions by name and does not look into their bodies; `mathri_tgamma_cr`'s, which the interpreter takes too long to build, is replaced by a trivial one at run time (`tgammaName` in `Mathri/Complex/Inst.lean`):

```sh
lake build Mathri.Complex.Inst Mathri.Complex.Registry
lake env lean --run MathriEmitComplex.lean c
tools/complex_table.py               # the page of the timings, without them
tools/doc_tables.py                  # its timings and the table above
tools/check_complex.py --rm          # against mpmath (accuracy) and libm (special values)
```
