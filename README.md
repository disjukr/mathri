# 🏮 Mathri: Festive Mathematical Library 🎆

**Mathri** is a mathematical library (libm) designed for the verifiable correctness and maximal applicability. In the current iteration, Mathri aims to provide [Lean](https://lean-lang.org/)-verified implementations of elementary functions with different speed-precision trade-offs.

The name "mathri" is named after _[matsuri](https://en.wikipedia.org/wiki/Japanese_festivals)_ and is a parody of [inari](https://github.com/unageek/inari), a Rust **in**terval **ari**thmetic library named after _[Inari](https://en.wikipedia.org/wiki/Inari\_%C5%8Ckami)_. What a terrible pun---sorry.

## Usage

```c
#include "mathri.h"

        float mathri_sinf_p3(float x);
//                   ---- --
//                    |    |
//                    |    +------ Logarithmic precision, ±2^3 ulps
//    Function name --+
//                    |    +------ Correctly rounded
//                    |    |  +--- Lane count, if vectorized
//                   _|__ _| _|_
mathri_f32x16 mathri_sinf_cr_x16(mathri_f32x16 x);
```

Naming rules:

* Every function starts with `mathri_` to avoid conflicts.
* The following function name is the ISO C name where there is one, and otherwise the usual one (of C++17, SciPy or Cephes). For example, `sin` is a sine function for binary64 and `sinf` is one for binary32.
* The precision suffix follows: `_cr` (correctly rounded), `_in` (interval variant) or `_pN` (maximum error ±2<sup>N</sup> ulps).
* A final `_xN` is the SPMD version on vectors of N lanes (see below): `_x4`, `_x8`, `_x16` for binary32 and `_x2`, `_x4`, `_x8` for binary64, i.e. 128-, 256- and 512-bit vectors.

Each function can be described with a long ladder with increasingly inaccurate programs in-between. The correctly rounded `_cr` is at the bottom, `_p0` is one step higher (conventionally reserved for faithful rounding), and `_p1`, `_p2` and so on are placed increasingly higher, up to 22 (binary32) or 51 (binary64) because no bits would be correct beyond that. Each step pointed by `_pN` is dense and runs the most inaccurate program at that step or lower; if there are only `_p0`, `_p7` and `_p20` programs, `_p1` through `_p6` would be same as `_p0` and `_p8` through `_p19` would be same as `_p7` and so on. This allows for the ABI stability because any update to programs and ladder is completely hidden from the public interface. `abi/exports.txt` and, for the special functions, `abi/exports_special.txt` list every public name; the printers fail if one would disappear.

Interval variants, `_in`, are out of ladders and compute useful bounds `[lo, hi]` of the exact result: `lo ≤ f(x) ≤ hi`. Bounds are represented by the structure `mathri_<valuetype>_in` with two fields `lo` and `hi` of that value type. Any resulting bounds are guaranteed to be at most 1 ulp wide if finite, and are either [max finite, +∞], [+∞, +∞], [-∞, min finite], [-∞, -∞] or [NaN, NaN] if non-finite. For finite results, it can be thought that they essentially compute the two directed roundings of the exact result at once. Exact values `v` give tight bounds `[v, v]`.

All functions keep their contracts in any standard IEEE 754 rounding mode: round-to-nearest-even (RN), round-down (RD), round-up (RU) and round-to-zero (RZ). In particular `_cr` always returns *the* exact result rounded accordingly. The scalar correctly rounded functions (`_cr`) raise the exceptions ISO C Annex F requires, but may also raise inexact or underflow when not required; the flags of `_pN`, `_in` and the vectorized functions are unspecified. In absolutely no circumstances `errno` is set. There is also absolutely no guarantee about the choice of implementations---for example, vectorized implementations sometimes differ from their scalar counterparts (typically for performance). FMA (fused multiply-add) is recommended but not required; any function requiring FMA has an FMA-free alternative path.

When `MATHRI_IMPLS` is set to 1 (typically for tests), `mathri.h` also declares every internal implementation function as `mathri_impl_<func>_<prec>` and also two tables `mathri_impls` and `mathri_exports`. They can be used to enumerate all available implementations for given function.

## Functions

`mathri.h` declares the functions in this table, which links to the page of each. The [special](#special-functions) and [complex functions](#complex-functions) have headers of their own.

| Functions | binary64, binary32 |
|---|---|
| Trigonometric | [`sin`](docs/sin.md) [`cos`](docs/cos.md) [`tan`](docs/tan.md) [`sinpi`](docs/pi.md) [`cospi`](docs/pi.md) [`tanpi`](docs/pi.md)<br>[`sinf`](docs/sinf.md) [`cosf`](docs/cosf.md) [`tanf`](docs/tanf.md) [`sinpif`](docs/pif.md) [`cospif`](docs/pif.md) [`tanpif`](docs/pif.md) |
| Inverse trigonometric | [`asin`](docs/atan.md) [`acos`](docs/atan.md) [`atan`](docs/atan.md) [`atan2`](docs/atan2.md) [`asinpi`](docs/asinpi.md) [`acospi`](docs/acospi.md) [`atanpi`](docs/atanpi.md) [`atan2pi`](docs/atan2pi.md)<br>[`asinf`](docs/atanf.md) [`acosf`](docs/atanf.md) [`atanf`](docs/atanf.md) [`atan2f`](docs/atan2f.md) [`asinpif`](docs/asinpif.md) [`acospif`](docs/acospif.md) [`atanpif`](docs/atanpif.md) [`atan2pif`](docs/atan2pif.md) |
| Hyperbolic | [`sinh`](docs/sinh.md) [`cosh`](docs/sinh.md) [`tanh`](docs/sinh.md) [`asinh`](docs/asinh.md) [`acosh`](docs/asinh.md) [`atanh`](docs/asinh.md)<br>[`sinhf`](docs/sinhf.md) [`coshf`](docs/sinhf.md) [`tanhf`](docs/sinhf.md) [`asinhf`](docs/asinhf.md) [`acoshf`](docs/asinhf.md) [`atanhf`](docs/asinhf.md) |
| Exponential | [`exp`](docs/exp.md) [`exp2`](docs/exp2.md) [`exp10`](docs/exp10.md) [`expm1`](docs/expm1.md) [`exp2m1`](docs/exp2m1.md) [`exp10m1`](docs/exp10m1.md)<br>[`expf`](docs/expf.md) [`exp2f`](docs/exp2f.md) [`exp10f`](docs/exp10f.md) [`expm1f`](docs/expm1f.md) [`exp2m1f`](docs/exp2m1f.md) [`exp10m1f`](docs/exp10m1f.md) |
| Logarithmic | [`log`](docs/log.md) [`log2`](docs/log2.md) [`log10`](docs/log10.md) [`log1p`](docs/log1p.md)/[`logp1`](docs/log1p.md) [`log2p1`](docs/log2p1.md) [`log10p1`](docs/log10p1.md)<br>[`logf`](docs/logf.md) [`log2f`](docs/log2f.md) [`log10f`](docs/log10f.md) [`log1pf`](docs/log1pf.md)/[`logp1f`](docs/log1pf.md) [`log2p1f`](docs/log2p1f.md) [`log10p1f`](docs/log10p1f.md) |
| Powers and roots | [`pow`](docs/pow.md) [`pown`](docs/pow.md) [`powr`](docs/pow.md) [`compoundn`](docs/compoundn.md) [`rootn`](docs/rootn.md) [`cbrt`](docs/cbrt.md) [`rsqrt`](docs/rsqrt.md) [`hypot`](docs/hypot.md)<br>[`powf`](docs/powf.md) [`pownf`](docs/powf.md) [`powrf`](docs/powf.md) [`compoundnf`](docs/compoundn.md) [`rootnf`](docs/rootn.md) [`cbrtf`](docs/cbrtf.md) [`rsqrtf`](docs/rsqrtf.md) [`hypotf`](docs/hypotf.md) |
| Error and gamma | [`erf`](docs/erf.md) [`erfc`](docs/erfc.md) [`tgamma`](docs/tgamma.md) [`lgamma`](docs/lgamma.md)<br>[`erff`](docs/erff.md) [`erfcf`](docs/erfcf.md) [`tgammaf`](docs/tgamma.md) [`lgammaf`](docs/lgamma.md) |

Each function's page tells how its programs work and what their proofs assume.

### Performance

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/overview.ryzen-9700x.svg" alt="Mathri against the best libm on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/overview.apple-m4.svg" alt="Mathri against the best libm on Apple M4" width="49%"></a>
</p>

Each dot is a function above, by its **latency** and (reciprocal) **throughput** in core cycles relative to the best of nine libraries: latency per call with each input depending on the previous result, throughput per element. Below 1× Mathri is faster. The best library is chosen for latency and for throughput separately, and by speed alone, whatever its accuracy: Apple's libm (macOS only), [CORE-MATH](https://core-math.gitlabpages.inria.fr/), glibc, [LLVM-libc](https://libc.llvm.org/), [musl](https://musl.libc.org/), [GSL](https://www.gnu.org/software/gsl/), [Cephes](https://www.netlib.org/cephes/), [Metallic](https://github.com/jdh8/metallic-rs) and [pxfm](https://github.com/awxkee/pxfm).

The graphs show the most usual case: scalar functions with FMA, in round-to-nearest, on typical inputs (e.g. `|y| ≤ 4` for the powers). In the directed rounding modes, and on inputs of every magnitude, most `_cr` functions are slower than the best library ([docs/timings.md](docs/timings.md#beyond-the-usual-case)). The [speed page](https://lifthrasiir.github.io/mathri/speed/) has the timings of every function in every case, the page of a function its graphs, and [docs/timings.md](docs/timings.md) says how and on what they were measured.

### Axioms

Each program comes with a Lean theorem (named in `mathri.h`) stating its error bound in ulps of the exact result. Normally Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`) are enough, but `_cr` functions are prone to the [table-maker's dilemma](https://en.wikipedia.org/wiki/Rounding#Table-maker's_dilemma) (TMD) so they require additional TMD axioms, mostly adopted from CORE-MATH's lists of hard-to-round inputs. In order to save the checking time, binary32 functions also require TMD "axioms" which are separately proven from the optional target `MathriTMD` ([`MathriTMD.lean`](MathriTMD.lean)); the pages of the functions, which list the axioms, tell which are. Where no search of hard-to-round inputs exists, there is no axiom either: a `_cr` function may then find that it cannot round its result, and reports the call on stderr and exits instead of returning (no input is known to do so). The theorem says that a run that returns is correctly rounded, and that no run fails where the axiom applies, which the page gives after its name.

### Complex functions

`mathri_complex.h` declares the complex versions of the functions in the table above by their ISO C names (`mathri_cexpf_pe0`, `mathri_csqrt_pe2`, …), those C23 only reserves (`cexp2`, `clog1p`, `csinpi`, …) included. Their suffixes say how the error is measured: with `_peN` the real and the imaginary part are each within 2<sup>N</sup> ulp of the part of the exact value *v*, in ulps of that part, as in [GNU MPC](https://www.multiprecision.org/); with `_pnN` each is within 2<sup>N</sup> ulp(|*v*|), and with `_pnNk` that bound grows with the condition of the function. Each function has one kind. The complex functions have no `_cr`, `_in` or vector versions. [docs/complex.md](docs/complex.md) lists the functions, their accuracy and the ones that are missing. `abi/exports.txt` does not cover their names yet.

### Special functions

`mathri_special.h` declares functions beyond the elementary ones, most of them not in ISO C, by their usual names: the error function's relatives (`erfcx`, `erfinv`, `dawson`, …), the normal distribution (`ndtr`, `ndtri`, `npdf`, …), activation functions and their kin (`gelu`, `silu`, `logistic`, `softmax2`, …), elliptic, exponential and Fresnel integrals, Bessel functions, trigonometric functions in degrees, reciprocal ones (`sec`, `coth`, …) and forms that avoid cancellation or overflow (`cosm1`, `exprel`, `sinc`, `log1pexp`, …). Their suffixes and promises are those above, with two more kinds of accuracy, `_pNk` and `_pNa`, for a few functions whose zeros cannot be bounded in ulps alone; not every function has both formats, `_cr` and `_in` exist for some of the binary32 ones only, and in binary64 the least `_pN` may be above `_p0`. [docs/special.md](docs/special.md) lists the functions, their accuracy and the axioms they assume.

## Validity

The validity of Mathri rests on the following:

1. **Specification.** Each program has a Lean theorem that states its accuracy against the exact real or complex function, as defined in Mathlib, FloatLib or Mathri itself: a maximum error in ulps (`_pN` and the complex functions), correct rounding (`_cr`) or a tight enclosure (`_in`). You have to trust that these statements say what you expect.
2. **Proof.** Lean checks that the program, written in an internal representation (IR) over FloatLib's model of IEEE 754 arithmetic, satisfies its theorem. This assumes nothing but Lean's three standard axioms and, for many `_cr` and `_in` functions, the TMD axioms [above](#axioms). Exception flags are not covered, as FloatLib does not model them yet.
3. **Translation to C.** The printer from the IR to C, the handwritten C beneath it (e.g. `c/prelude.h`), the C compiler and the hardware are trusted, not formally verified.
4. **Tests.** The generated C is therefore also tested, mainly against MPFR (or reference tables made with it) and CORE-MATH, and mpmath for the complex functions. Univariate binary32 functions in `mathri.h` are tested on all 2<sup>32</sup> inputs, and the others on random and targeted inputs. The exception flags of the scalar `_cr` functions in `mathri.h`, except inexact, are only checked this way.

## Building

The C sources in [`c/`](c/) are generated from the proofs and committed, so Lean is not needed to use them:

```sh
make -C c -j                         # c/build/libmathri.a, with -O3 -march=native by default
make -C c -j CFLAGS='-O2 -mfma'      # or your own flags; the required ones below are always added
```

Link `c/build/libmathri.a` and include `c/mathri.h` (or `c/mathri_special.h`, `c/mathri_complex.h`); the build prints `MATHRI_FMA` (below). Any other build system can do the same: compile every `.c` file under `c/`, preferably into a static library so that only the functions in use get linked. The C is C99 with GNU C vector extensions (GCC or Clang) and no dependencies, not even libm. `mathri.h` can be read from C++ as well, and by other compilers (MSVC) for the scalar functions alone. The proofs rely on IEEE 754 binary32 and binary64 semantics, so it has to be compiled with:

* `-ffp-contract=off`, and no `-ffast-math`,
* `FLT_EVAL_METHOD == 0`.

The C refuses to compile when it can detect a violation.

**Enable FMA whenever possible, e.g. `-mfma` on x86-64.** It is essential for the performance and alternative implementations are significantly slower. `c/Makefile` already does so with its default flags; this only matters for your own flags or build system. FMA is used when the target has one (`__FMA__` or `__ARM_FEATURE_FMA`, e.g. `-mfma` on x86-64) and `MATHRI_NO_FMA` is not defined; `MATHRI_FMA` tells which way it went. Each function checks the rounding mode on entry, which costs about one cycle; `-DMATHRI_RM_GUARD=0` drops the check for callers that never leave round-to-nearest. A few correctly rounded functions are not proved for every input, and abort with a message on an input harder to round than their proofs allow: `mathri_atan2_cr`, `mathri_pow_cr`, `mathri_powr_cr` and `mathri_pown_cr` unless the exponent is an integer from -180 to 13113, `mathri_rootn_cr` unless `n` is from -4 to 4, and `mathri_compoundn_cr` outside a few ranges ([docs/compoundn.md](docs/compoundn.md#binary64-_cr-and-_in)). For the powers, `rootn` and `compoundn` this holds in every rounding mode, as for their interval versions (`_in`): a call that returns is correct.

To check the proofs and generate the C again, you need Lean (the version in `lean-toolchain`) with Lake:

```sh
tools/buildpar.py                    # checks every proof within a memory budget (a plain `lake build` may run out)
tools/buildpar.py --root MathriTMD   # optional: proves the axioms of binary32 functions marked so (~10 minutes each)
lake build mathri-emit               # the C printer
.lake/build/bin/mathri-emit c        # writes c/
tools/reftab.py                      # downloads the reference tables for the exhaustive tests
tools/check_c.py                     # tests binary32 against MPFR (exhaustively for one argument)
tools/check_c64.py                   # tests binary64 on random and hard-to-round inputs against MPFR
```

Complex and special functions have printers of their own. Both read functions or tables that `mathri-emit` prints, so print them again after it:

```sh
lake build Mathri.Complex.Inst Mathri.Complex.Registry
lake env lean --run MathriEmitComplex.lean c
lake build mathri-emit-special
.lake/build/bin/mathri-emit-special c
```

The tests compile the C into their own archives under `build/` (with test-only code and `-O2`); link `c/build/libmathri.a` instead.

`mathri-emit` only prints functions whose proofs have been checked, and does not compile if any of them rests on an axiom beyond Lean's three and the TMD axioms. See [`DEVELOPING.md`](DEVELOPING.md) for more.

## Bibliography

- Alexei Sibidanov, Paul Zimmermann and Stéphane Glondu. **The CORE-MATH Project.** 29th IEEE Symposium on Computer Arithmetic (ARITH 2022). <https://core-math.gitlabpages.inria.fr/>. The source of the hard-to-round inputs behind the binary64 TMD axioms, and the reference for the correctly rounded functions.
- Robert Joseph George, Will Adkisson and Anima Anandkumar. **FloatLib: Verified Floating-Point Arithmetic in Lean.** arXiv:2609.19352, 2026. <https://arxiv.org/abs/2609.19352>, <https://github.com/lean-dojo/FloatLib>. The floating-point model that every proof here is stated in.
- Vincent Lefèvre, Tue Ly and Paul Zimmermann. **Computing Hard-to-Round Cases of sin, cos, tan in Double Precision.** 33rd IEEE International Symposium on Computer Arithmetic (ARITH 2026). <https://www.arith2026.org/papers/Computing%20hard-to-round%20cases%20of%20sin_2C%20cos_2C%20tan%20in%20double%20precisio.pdf>. The search for the binary64 hard-to-round cases of `sin`, `cos` and `tan` that the TMD axioms' margin is taken from.

## License

Mathri is a Public Domain ([equivalent](./LICENSE.txt)) software. This software was mostly written by Gemini 4 Neon and Claude Opus 5.5, after multiple false starts (either by hand or by agents).

