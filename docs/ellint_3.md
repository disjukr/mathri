# `mathri_ellint_3_*`, `mathri_ellint_3f_*`: the incomplete elliptic integral of the third kind

`ellint_3(k, ν, φ) = Π(ν, φ, k) = ∫₀^φ dθ/((1 - ν sin²θ)√(1 - k² sin²θ))`, of the modulus `k`, the characteristic `ν` and the amplitude `φ`, with the arguments and the sign of `ν` of C++17's `std::ellint_3(k, ν, φ)` (`Mathri/Special/Ellint3/Spec.lean`): for `|k| ≤ 1`, any `ν` and any `φ`. Where the path crosses the poles `ν sin²θ = 1`, which it can for `ν > 1`, it is the Cauchy principal value.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_ellint_3f_pNk`, `N ≥ 0` | within 2<sup>N</sup>(1 + κ) ulp | `Mathri.Special.Ellint3.F32.P0K.Gen.p0`, `p0NoFma` | none |
| `mathri_ellint_3_pNk`, `N ≥ 0` | within 2<sup>N</sup>(1 + κ) ulp | `Mathri.Special.Ellint3.F64.P0K.Gen.p0`, `p0NoFma` | none |

There is no `_cr` and no `_in`, as no bound is known of how near the arguments come to a zero or to a pole.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_ellint_P` | (-1, 1)² × [-π/2, π/2] | 512 / 452 | 516 / 457 | 517 / 458 | 517 / 459 |
| | All (log-uniform) | 1320 / 1267 | 1323 / 1273 | 1322 / 1273 | 1323 / 1274 |
| `mathri_ellint_3f_p0k` | (-1, 1)² × [-π/2, π/2] | 205 / 141<br>(237 / 181) | 308 / 306<br>(360 / 358) | 307 / 305<br>(359 / 359) | 307 / 305<br>(358 / 358) |
| | All (log-uniform) | 157 / 142<br>(216 / 170) | 298 / 297<br>(333 / 331) | 297 / 297<br>(333 / 330) | 296 / 296<br>(331 / 330) |
| `mathri_ellint_3f_p0k_x4` | (-1, 1)² × [-π/2, π/2] | 335 / 77.6<br>(383 / 90.6) | 474 / 119<br>(519 / 130) | 471 / 118<br>(518 / 130) | 470 / 118<br>(518 / 130) |
| | All (log-uniform) | 702 / 163<br>(742 / 178) | 836 / 209<br>(850 / 213) | 835 / 209<br>(849 / 213) | 834 / 208<br>(849 / 213) |
| `mathri_ellint_3f_p0k_x8` | (-1, 1)² × [-π/2, π/2] | 597 / 72.7<br>(740 / 89.5) | 751 / 93.1<br>(861 / 107) | 750 / 92.8<br>(862 / 107) | 751 / 92.8<br>(861 / 107) |
| | All (log-uniform) | 1533 / 185<br>(1503 / 185) | 1657 / 206<br>(1619 / 202) | 1656 / 206<br>(1619 / 202) | 1657 / 206<br>(1619 / 201) |
| `mathri_ellint_3f_p0k_x16` | (-1, 1)² × [-π/2, π/2] | 1190 / 73.8<br>(1494 / 92.9) | 1372 / 85.3<br>(1633 / 102) | 1370 / 85.1<br>(1632 / 102) | 1369 / 85.0<br>(1633 / 102) |
| | All (log-uniform) | 3314 / 206<br>(3163 / 197) | 3481 / 217<br>(3291 / 206) | 3474 / 217<br>(3292 / 206) | 3475 / 217<br>(3291 / 206) |
| GSL `gsl_sf_ellint_P` | (-1, 1)² × [-π/2, π/2] | 508 / 452 | 513 / 457 | 513 / 456 | 512 / 456 |
| | All (log-uniform) | 1187 / 1140 | 1189 / 1147 | 1191 / 1147 | 1190 / 1147 |
| `mathri_ellint_3_p0k` | (-1, 1)² × [-π/2, π/2] | 517 / 429<br>(851 / 755) | 642 / 638<br>(965 / 961) | 642 / 637<br>(964 / 961) | 643 / 636<br>(964 / 961) |
| | All (log-uniform) | 476 / 444<br>(773 / 732) | 642 / 638<br>(938 / 935) | 641 / 638<br>(938 / 935) | 641 / 638<br>(938 / 935) |
| `mathri_ellint_3_p0k_x2` | (-1, 1)² × [-π/2, π/2] | 605 / 269<br>(891 / 430) | 743 / 372<br>(1025 / 513) | 743 / 373<br>(1025 / 513) | 744 / 373<br>(1026 / 513) |
| | All (log-uniform) | 1047 / 459<br>(1603 / 743) | 1164 / 584<br>(1711 / 856) | 1165 / 583<br>(1709 / 856) | 1167 / 584<br>(1711 / 856) |
| `mathri_ellint_3_p0k_x4` | (-1, 1)² × [-π/2, π/2] | 973 / 239<br>(1514 / 373) | 1122 / 278<br>(1654 / 411) | 1122 / 278<br>(1654 / 411) | 1122 / 278<br>(1654 / 411) |
| | All (log-uniform) | 2128 / 501<br>(3397 / 816) | 2249 / 560<br>(3519 / 877) | 2248 / 560<br>(3519 / 877) | 2249 / 560<br>(3516 / 877) |
| `mathri_ellint_3_p0k_x8` | (-1, 1)² × [-π/2, π/2] | 1792 / 223<br>(2791 / 349) | 1951 / 243<br>(2945 / 368) | 1951 / 243<br>(2947 / 368) | 1951 / 243<br>(2948 / 368) |
| | All (log-uniform) | 4564 / 564<br>(7293 / 906) | 4733 / 591<br>(7471 / 933) | 4735 / 591<br>(7472 / 933) | 4735 / 591<br>(7471 / 932) |

## The promise

`κ = (|k·∂Π/∂k| + |ν·∂Π/∂ν| + |φ·∂Π/∂φ|)/|Π|` is the condition number: arguments off by one part in 2<sup>24</sup> change `Π` by up to `2^-24·κ` of itself (in binary64, `2^-53` stands everywhere for `2^-24`). The theorem has `D = κ·|Π|`, which stays finite at a zero of `Π`:

    |f - Π| ≤ 2^N·(ulp(Π) + 2^-24·D)

Two theorems promise more, for the program behind every name:

* **`p0_strong`**: `D = |φ·∂Π/∂φ| = |φ|/(|1 - ν sin²φ|·√(1 - k² sin²φ))` suffices, the term of `φ` alone.
* **`p0_ulp`**: within one ulp, without `D`, in binary64 for `ν ≤ 1` (for `ν = 1` with `|φ| < π/2`), and in binary32
  * for `ν < 1` at every `φ`, and for `ν = 1` with `|φ| < π/2`;
  * for `ν > 1` with `|φ| < π/2`, where `cos²φ ≤ 2^9·(1 - ν sin²φ)`: up to the pole but for its neighbourhood.

So `κ` matters for `ν > 1` only, next to a pole and beyond it. There `Π` runs from one infinity to the other between two poles, and has a zero on the way.

An example: for `k = 0.9`, `ν = 5` the pole is at `φ = 0.4636…` and the zero at `φ₀ = 1.1139332…`. At `φ₀ + 10^-3`, `Π = -5.60·10^-4`: the promise is an error of at most 1093 ulp, and 641 by `p0_strong`. In absolute terms these are `6.4·10^-8` and `3.7·10^-8`; a change of `φ` by half its own ulp moves `Π` by `3.3·10^-8`. At `φ₀ + 10^-2` the bounds are 139 and 82 ulp, and at `φ₀ + 0.4` 4.5 ulp by `p0_strong`.

**Next to a pole.** Where `ν sin²φ = 1` exactly, the promise says only that the result is not a NaN; the program gives a finite number. No binary32 arguments but `φ = 0` can be there, as the sine of a rational number other than 0 is transcendental (that is not proved in Lean). The nearest that they come, over every binary32 `φ` and the `ν` around `1/sin²φ`, by `tools/ellint3_poles.py` in about a minute (Ryzen 7 9700X, 16 threads):

| `φ` | smallest `\|1 - ν sin²φ\|` | at |
|---|---|---|
| below `2^-12` | `2^-127.58` | `φ = 0x1p-63`, `ν = 0x1p126` |
| `2^-12` to `π/2` | `2^-51.59` | `φ = 0x1.0b4bfep-2`, `ν = 0x1.e07356p3` |
| above `π/2` | `2^-54.22` | `φ = 0x1.88af68p41`, `ν = 0x1.3b58fap0` |

The proof does not use this search.

In binary64 there was no such search. For `φ = 2^-j` and `ν = 4^j`, `1 - ν sin²φ` is about `φ²/3`, down to `2^-1023.6`; the tests have these inputs.

## Special values

| Input | Result |
|---|---|
| `φ = ±0`, `\|k\| ≤ 1`, `ν` not a NaN | `φ` |
| `\|φ\| ≥ π/2` with `\|k\| = 1` or `ν = 1`, or `φ = ±∞`; `ν ≤ 1` | `±∞` with the sign of `φ` (division by zero for a finite `φ`) |
| the same, `ν > 1` | `∓∞`, the other sign |
| `φ = ±∞`, `k = 0`, `ν > 1` | NaN (invalid): the integral has no limit |
| `ν = -∞` | `±0` with the sign of `φ` |
| `ν = +∞` | `∓0`, the other sign |
| `ν = ±∞` with `φ = ±∞`, or with `\|k\| = 1` and `\|φ\| ≥ π/2` | NaN (invalid) |
| `\|k\| > 1`, or a NaN | NaN |

## Other libraries

| | Arguments | Integrand |
|---|---|---|
| here, C++17 `std::ellint_3` | `(k, ν, φ)` | `1/((1 - ν sin²θ)√(1 - k² sin²θ))` |
| Boost `ellint_3` | `(k, ν, φ)` | the same |
| GSL `gsl_sf_ellint_P` | `(φ, k, n, mode)` | `1 + n sin²θ`: `n = -ν` |
| SciPy | none; by `elliprf`, `elliprj` | `s·R_F(c², q, 1) + (ν/3)s³·R_J(c², q, 1, 1 - ν s²)`, `s = sin φ`, `c = cos φ`, `q = 1 - k² s²` |

Beyond a pole (`k = 0.6`, `ν = 2.5`, `φ = 1`) Boost 1.74 and the `std::ellint_3` of GCC 11 throw an exception.

## The binary32 program

In binary64, rounded once at the end. With `s = sin φ`, `c = |cos φ|`, `m = k²` (exact), `q = c² + (1 - m)s²`:

* `Π(ν, φ)` is split into a part with the pole and a part without. For `m < ν²`, `Π = s·T - X(N)` with `N = m/ν`; otherwise `Π = F + X(ν)`. `X(N) = ∫₀^φ N sin²θ/((1 - N sin²θ)√(1 - m sin²θ)) dθ`, and always `N² ≤ m` and `N < 1`, so `X` has no pole.
* `T` is elementary: with `b² = |ν - 1||1 - m/ν|s²` and `E = c√q`, `T = arctan(b/E)/b` for `ν < 1`, and for `ν > 1` `T = log(1 + 2l(l + h)/(|w|(1 - N s²)))/(2b)`, `l ≤ h` the two of `b` and `E`, `w = 1 - ν s²` (`Tau.lean`). It has one form on both sides of the pole, in which only `|w|` occurs; so a `w` whose computed sign is wrong does no harm. `|w|` is not let below `2^-52·c²`, and the logarithm stays finite.
* `F` and `X` come together from three halvings of the angle, or six for `q < 0.05`, each with a term `R_C(1, 1 + e)`, and one polynomial for each at the end (`Core.lean`, `Halv.lean`, `End.lean`). This is Carlson's duplication of `R_F` and `R_J`.
* Beyond `π/2`, `Π(φ) = 2n·K ± s·V`, with `n` the multiple of `π` nearest to `φ`, `V` what stands above, and `K` the program of [`comp_ellint_3f`](comp_ellint_3.md).
* Below `2^-12` the result is `φ` as long as `|ν|φ² ≤ 2^-26`. For a larger `ν`, `T` is what counts, and below `2^-26` nothing else (`Tiny.lean`).
* For `ν = 1`, `|k| = 1`, `Π = (s/c² + artanh s)/2`.

`sin φ` and `cos φ` come as in [`ellint_1f`](ellint_1.md).

## The proof

`Π` is defined as the limit of the integral without `|1 - ν sin²θ| < ε` (`Mathri/Special/Real/EllP.lean`), and the split, the halving and the reduction by multiples of `π` are proved for it by the derivatives of both sides (`EllPT.lean`, `EllPHalf.lean`, `EllPRed.lean`).

The parts of `Π` cancel where it has its zero. What bounds the error there is that each part is no larger than `|Π|` and a small multiple of `|φ·∂Π/∂φ|`: the logarithm is at most `2|sin φ|/(|w|√q)`, on both sides of the pole (`EllPCond.lean`), and `X`, and beyond `π/2` also `2n·K`, is the difference of `Π` and such a logarithm. The binary64 value is within `3·10^-9·(|Π| + D)`, or `1.45·10^-8·|Π|` where a pure ulp is promised; `2^-26 = 1.49·10^-8` is a quarter of an ulp, to which the rounding adds a half.

## The binary64 program

The split is the same, `Π = F + X(ν)` for `-|k| < ν ≤ |k|` and `Π = T - X(m/ν)` for the other `ν`, with all of it in pairs of doubles (`Mathri/Special/Ellint3/F64/`, `quadP`). The last addition is the only rounding that counts.

* `sin r`, `cos r` and the multiple of `π` nearest to `φ` are those of [`ellint_1`](ellint64.md), the complete integral that of [`comp_ellint_3`](comp_ellint_3_64.md).
* **Arguments replaced** (`Args.lean`). `|k| < 2^-40` becomes `2^-40` and `|ν| < 2^-80` becomes `2^-80`; for `|k| = 1` and `ν = 1`, with `|φ| < π/2`, `1 - k²` and `1 - ν` become `2^-201` and `2^-200`. Then no part of the program meets a zero. Each changes `Π` by less than `2^-70` of itself for `ν ≤ 1`, and by less than `2^-70·D` for `ν > 1`.
* **Arguments scaled** (`Scale.lean`, `coldF`). `|ν| ≥ 2^251` is divided by `4^j`: `Π` goes nearly as `1/√-ν` for `ν < 0` and as `1/ν` for `ν > 0`, and the result is multiplied by the power of two that this gives. `|φ| ≥ 2^400` comes with a factor `2^-600`, so that no sum overflows before the result does.
* **`|φ| < 2^-26`** (`Tiny.lean`). The result is `φ` for `|ν|φ² < 2^-57`, else `φ + φ³(ν/3 + m/6)` for `|ν| < 1024`, else the elementary part `T` with `sin²φ = φ² - φ⁴/3`, in pairs and with powers of two taken out of `ν` and `φ`.

The bounds of the proof, in units of `2^-53`, before the last addition: `0.4998·|Π|` for `ν ≤ 1`, and `0.4998·|Π| + D/2` for `ν > 1` (`Shell.lean`, `Main.lean`). The addition itself rounds by half an ulp of its result. That result can lie in the binade above `Π`, whose ulp is twice as large; a bound of half a unit before it is what still gives one ulp of `Π` (`Last.lean`).

## Tests

`tests/ext_ellint_3.c`, against Carlson's duplication in MPFR, in the four rounding modes: random arguments of every size, near poles, zeros and multiples of `π/2`, and the arguments nearest to a pole. The bounds tested are those of `p0_strong` and `p0_ulp`. The reference itself is compared with sums over the definition, principal values included.

`tests/ext_ellint_3_64.c` does the same for binary64, with `D = 0` for `ν ≤ 1` only, and with the arguments about every choice of the program: where `ν` and `k` are replaced, where `ν` and `φ` are scaled, and tiny `φ` with `|ν|φ²` from `2^-62` to `2^40`. The reference takes DLMF 19.7.8 for `ν ≤ -1` too, as the other formula cancels there; it is checked against sums over the definition and, for `k = 0` and `-ν` up to `2^1000`, against the closed form. The SPMD versions are compared with the scalar one bit for bit.
