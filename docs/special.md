# Special functions

`mathri_special.h` declares these functions beyond the elementary ones beside the others, with the same suffixes and promises (see the [README](../README.md#functions)).

## Names and conventions

A function has its ISO C or C++ name where there is one, otherwise the usual name of SciPy, Cephes or pxfm. The same name is not always the same function elsewhere, nor the same function always under one name:

| Here | Function | Elsewhere |
|------|----------|-----------|
| `riemann_zeta(s)` | ζ(s) | C++ `riemann_zeta`; SciPy `zeta(s)`; Cephes `zetac(s)` is ζ(s) − 1 |
| `zeta(s, q)` | the Hurwitz ζ(s, q) = Σ (n+q)<sup>-s</sup> from n = 0 | SciPy and Cephes `zeta(x, q)`; not the function of one argument |
| `digamma` | Γ′(x)/Γ(x) | Cephes and SciPy `psi` |
| `lbeta(a, b)` | log\|B(a, b)\| | GSL and pxfm `lnbeta`, SciPy `betaln`, Cephes `lbeta` |
| `gamma_p(a, x)`, `gamma_q(a, x)` | the regularized incomplete gamma functions, P + Q = 1 | Boost `gamma_p`, `gamma_q`; SciPy `gammainc`, `gammaincc`; Cephes `igam`, `igamc`. Not divided by Γ(a): Boost `tgamma_lower`, `tgamma` |
| `betainc_reg(a, b, x)` | the regularized I<sub>x</sub>(a, b) | SciPy `betainc`, Cephes `incbet`, Boost `ibeta(a, b, x)` |
| `comp_ellint_1(k)`, `ellint_1(k, φ)`, … | K, E, Π and the incomplete F, E, Π in the **modulus** k, arguments in the order of C++17 | GSL and Boost take k too; SciPy `ellipk(m)`, `ellipkinc(φ, m)`, … the **parameter** m = k²; Cephes `ellpk` takes 1 − m |
| `ellint_3(k, ν, φ)`, `comp_ellint_3(k, ν)` | ∫ dθ / ((1 − **ν** sin²θ)√(1 − k² sin²θ)) | the sign of C++ and Boost; GSL has 1 **+** n sin²θ: n = −ν |
| `expint(x)`, `expint_e1(x)` | Ei(x); E₁(x) = −Ei(−x) for x > 0 | C++ `expint` is Ei; SciPy `expi`, `exp1`; Boost `expint(x)`, `expint(1, x)` |
| `dilog(x)` | Re Li₂(x) | GSL `dilog`; Cephes and SciPy `spence(z)` is Li₂(1 − z) |
| `si`, `ci`, `shi`, `chi` | ∫₀ˣ sin t/t dt, γ + log x + ∫₀ˣ (cos t − 1)/t dt, and the hyperbolic ones | GSL `Si`, `Ci`, `Shi`, `Chi`; Cephes and SciPy `sici`, `shichi` return two |
| `fresnel_s`, `fresnel_c` | ∫₀ˣ sin(**π**t²/**2**) dt, ∫₀ˣ cos(**π**t²/**2**) dt | Cephes `fresnl`, SciPy `fresnel` alike; some books have sin t² |
| `jnf(n, x)`, `ynf(n, x)`, `j0`, `j1`, `y0`, `y1` | the Bessel functions J, Y; the order `n` is an `int` and comes first | POSIX (XSI) `jn`, `yn`, `j0`, …, in `double` only; `jnf`, `ynf` in glibc and musl |
| `i0`, `i1`, `i2`, `k0`, `k1`, `k2` | the modified ones, I, K | those with `e` are scaled: `i0e(x)` = e<sup>-\|x\|</sup>I₀(x), `k0e(x)` = e<sup>x</sup>K₀(x) |
| `ivf(v, x)`, `kvf(v, x)` | I, K of a real order `v`, which comes first and may be negative | C++17 `cyl_bessel_i`, `cyl_bessel_k`, for v ≥ 0; GSL `Inu`, `Knu`; names of Cephes and SciPy |
| `sinc(x)`, `sincpi(x)` | sin(x)/x, sin(πx)/(πx) | `sinc` is C++ `sph_bessel(0, x)`; NumPy's `sinc` is `sincpi` |
| `jincpi(x)` | 2J₁(πx)/(πx), 1 at 0 | pxfm; other `jinc`s are half of it, or without π |
| `logaddexp`, `rel_entr`, `kl_div` | log(e<sup>x</sup>+e<sup>y</sup>), x·log(x/y), x·log(x/y) − x + y | SciPy and NumPy; pxfm `logaddexp` |
| `log1pmx(x)` | log(1+x) − x | also `logp1mx`; negative, not x − log(1+x) |
| `powm1`, `sinmx`, `cosm1` | x<sup>y</sup> − 1, sin(x) − x, cos(x) − 1 | pxfm; Boost `powm1` |
| `rsqrt`, `rcbrt`, `rerf` | 1/√x, 1/∛x, 1/erf(x) | pxfm |
| `cathetus(x, y)` | √(x² − y²) | pxfm |
| `hypot3(x, y, z)` | √(x² + y² + z²) | C++17 `std::hypot` of three arguments |
| `sincos`, `sincospi` | sine and cosine at once, as a struct `{sin, cos}` returned | glibc's `sincos` writes through two pointers |
| `gd`, `invgd` | the Gudermannian 2·atan(tanh(x/2)) and its inverse | |
| `lambertw0`, `lambertwm1` | the branches W₀ ≥ −1 and W₋₁ ≤ −1 | GSL `lambert_W0`, `lambert_Wm1`; SciPy `lambertw(x, 0)`, `lambertw(x, -1)` |

## The accuracy `_pNk`

A name that ends in `_pNk` promises an error of at most 2<sup>N</sup>(1 + κ) ulp, where κ = Σ|*x*<sub>i</sub> ∂f/∂*x*<sub>i</sub>| / |f| is the condition number of the function at its arguments *x*<sub>i</sub>: how many times larger than their relative errors the relative error of the result is. Such a result is as good as the exact result for arguments that are off by about 2<sup>N</sup> ulp.

Functions have it whose zeros or poles the arguments can come near without a known bound: next to one, κ grows without limit, and a plain `_pN` would have to state how near. Away from them κ is mostly small, and the promise is nearly that of `_pN`. An integer argument is exact and is not in κ. The complex functions' `_pnNk` ([complex.md](complex.md#accuracy)) is alike, with a κ given for each function.

## The functions

Most of these functions are not in ISO C. The timings are as in the README, latency / throughput in core cycles of an Apple M4 on typical inputs ([timings.md](timings.md)), and **Best libm** is the better of its two libraries that have special functions, GSL (ˢ; for the binary32 functions too, its binary64 one rounded) and Cephes (ᵏ). More timings are on each function's page. The column `_pN` has the most accurate one; `Φ` is the distribution function of the standard normal law. Their axioms are not from CORE-MATH but state the outcome of our own searches through every binary32 input of a range, with MPFR (for `erfinvf`, `erfcinvf` and `ndtrif`, where the proved binary64 program leaves a doubt); the function's page describes the search, and `MathriTMD` does not prove them. `acotf` rests on those of `atan2f`. `logaddexpf` rests on an axiom of another kind, on how near 0 its result can come.

| Function | | Best libm | `_cr` | `_pN` from | `_in` | Assumptions |
|----------|-|-----------|-------|------------|-------|-------------|
| **[`acosd`](asind.md)** | 180·acos(x)/π | — | — | `_p0`: 72.0 / 16.8 | — |  |
| **[`acosdf`](asindf.md)** | acos(x)·180/π | — | — | `_p0`: 154 / 38.6 | — |  |
| **[`acot`](acot.md)** | atan(1/x) | — | — | `_p0`: 122 / 26.4 | — |  |
| **[`acotf`](acot.md)** | atan(1/x) | — | 103 / 19.6 | `_p0`: 103 / 19.6 | 116 / 23.7 | [`atan2f_tmd`](../Mathri/Atan2/F32/CR/TMD.lean#L40), [`atan2f_in_tmd`](../Mathri/Atan2/F32/IN/TMD.lean#L40) |
| **[`acoth`](acoth.md)** | atanh(1/x) | — | — | `_p0`: 109 / 29.4 | — |  |
| **[`acothf`](acoth.md)** | atanh(1/x) | — | — | `_p0`: 128 / 37.6 | — |  |
| **[`acsc`](acsc.md)** | asin(1/x) | — | — | `_p0`: 141 / 42.3 | — |  |
| **[`acscf`](acsc.md)** | asin(1/x) | — | — | `_p0`: 149 / 29.5 | — |  |
| **[`acsch`](acsch.md)** | asinh(1/x) | — | — | `_p0`: 114 / 38.7 | — |  |
| **[`acschf`](acsch.md)** | asinh(1/x) | — | — | `_p0`: 109 / 28.1 | — |  |
| **[`agm`](agm.md)** | the arithmetic–geometric mean of x and y | — | — | `_p6`: 241 / 73.4 | — |  |
| **[`agmf`](agm.md)** | the arithmetic–geometric mean of x and y | — | — | `_p0`: 172 / 35.2 | — |  |
| **[`asec`](asec.md)** | acos(1/x) | — | — | `_p0`: 142 / 49.8 | — |  |
| **[`asecf`](asec.md)** | acos(1/x) | — | 148 / 53.6 | `_p0`: 148 / 53.6 | 163 / 55.4 | [`asecf_cell`](../Mathri/Special/Asec/F32/CR/TMD.lean#L66) |
| **[`asech`](asech.md)** | acosh(1/x) | — | — | `_p0`: 118 / 43.1 | — |  |
| **[`asechf`](asech.md)** | acosh(1/x) | — | — | `_p0`: 127 / 32.1 | — |  |
| **[`asind`](asind.md)** | 180·asin(x)/π | — | — | `_p0`: 71.9 / 14.3 | — |  |
| **[`asindf`](asindf.md)** | asin(x)·180/π | — | — | `_p0`: 154 / 32.3 | — |  |
| **[`atand`](asind.md)** | 180·atan(x)/π | — | — | `_p0`: 60.1 / 9.0 | — |  |
| **[`atandf`](asindf.md)** | atan(x)·180/π | — | — | `_p0`: 100 / 20.4 | — |  |
| **[`beta`](beta64.md)** | Γ(a)Γ(b)/Γ(a+b) | 147ᵏ / 120ᵖ | — | `_p0`: 146 / 71.7 | — |  |
| **[`betaf`](beta.md)** | Γ(a)Γ(b)/Γ(a+b) | 112ᵏ / 68.3ᵖ | — | `_p0`: 335 / 247 | — |  |
| **[`betainc_regf`](betainc_reg.md)** | I<sub>x</sub>(a, b) | 333ᵖ / 313ᵖ | — | `_p0`: 295 / 205 | — |  |
| **[`cathetus`](cathetus.md)** | √(x²-y²) | 48.6ᵖ / 6.7ᵖ | — | `_p0`: 36.4 / 4.0 | — |  |
| **[`cathetusf`](cathetus.md)** | √(x²-y²) | 28.0ᵖ / 5.0ᵖ | 32.1 / 5.0 | `_p0`: 32.1 / 5.0 | 49.3 / 9.6 | — |
| **[`chi`](chi.md)** | Chi(x) | 254ᵏ / 174ˢ | — | `_p0`: 52.7 / 14.2 | — |  |
| **[`chif`](chi.md)** | Chi(x) | 191ᵏ / 116ᵏ | — | `_p0`: 58.8 / 16.2 | — |  |
| **[`ci`](ci.md)** | Ci(x) | 99.2ᵏ / 49.0ˢ | — | `_p0` (8 ≤ x < 2<sup>120</sup>: 1 ulp or 2<sup>-55</sup>/x): 50.0 / 13.5 | — |  |
| **[`cif`](ci.md)** | Ci(x) | 110ᵏ / 52.5ˢ | — | `_p0` (8 ≤ x < 2<sup>120</sup>: 1 ulp or 2<sup>-52</sup>/x): 56.2 / 13.9 | — |  |
| **[`comp_ellint_1`](comp_ellint_1.md)** | K(k), modulus k | 104ᵏ / 68.0ᵏ | — | `_p5`: 160 / 31.0 | — |  |
| **[`comp_ellint_1f`](comp_ellint_1.md)** | K(k), modulus k | 104ᵏ / 57.1ᵏ | — | `_p0`: 166 / 33.0 | — |  |
| **[`comp_ellint_2`](comp_ellint_2.md)** | E(k), modulus k | 104ᵏ / 68.3ᵏ | — | `_p16`: 171 / 35.6 | — |  |
| **[`comp_ellint_2f`](comp_ellint_2.md)** | E(k), modulus k | 103ᵏ / 56.1ᵏ | — | `_p0`: 179 / 40.7 | — |  |
| **[`comp_ellint_3`](comp_ellint_3_64.md)** | Π(ν, k), modulus k | 586ˢ / 479ˢ | — | `_p0`: 297 / 171 | — |  |
| **[`comp_ellint_3f`](comp_ellint_3.md)** | Π(ν, k), modulus k | 586ˢ / 479ˢ | — | `_p0`: 161 / 54.3 | — |  |
| **[`cosd`](sind.md)** | cos(πx/180) | 120ᵏ / 58.9ᵏ | — | `_p0`: 99.0 / 15.6 | — |  |
| **[`cosdf`](sindf.md)** | cos(πx/180) | 93.0ᵏ / 12.5ᵏ | 88.2 / 10.7 | `_p0`: 88.3 / 10.2 | 111 / 20.3 | [`cosdf_tmd`](../Mathri/Special/Deg/F32/CR/TMD.lean#L352), [`cosdf_in_tmd`](../Mathri/Special/Deg/F32/IN/TMD.lean#L94) |
| **[`cosm1`](cosm1.md)** | cos(x)-1 | 83.1ᵖ / 20.9ᵖ | — | `_p0`: 74.5 / 19.4 | — |  |
| **[`cosm1f`](cosm1.md)** | cos(x)-1 | 58.8ᵖ / 10.2ᵖ | — | `_p0`: 50.6 / 9.0 | — |  |
| **[`cot`](cot.md)** | 1/tan(x) | 67.0ᵖ / 13.4ᵖ | — | `_p0`: 85.5 / 21.8 | — |  |
| **[`cotf`](cotf.md)** | 1/tan(x) | 48.2ᵖ / 7.0ᵖ | 58.0 / 9.8 | `_p0`: 58.0 / 9.8 | 72.5 / 11.2 | [`cotf_cell`](../Mathri/Special/Cot/F32/CR/TMD.lean#L259) |
| **[`coth`](sech.md)** | 1/tanh(x) | — | — | `_p0`: 105 / 24.4 | — |  |
| **[`cothf`](sech.md)** | 1/tanh(x) | — | 87.5 / 16.9 | `_p0`: 87.5 / 16.9 | 102 / 18.5 | [`cothf_cell`](../Mathri/Special/Sech/F32/CR/TMD.lean#L97) |
| **[`cotpi`](cotpi.md)** | 1/tan(πx) | 69.2ᵖ / 13.4ᵖ | — | `_p0`: 49.2 / 11.9 | — |  |
| **[`cotpif`](cotpi.md)** | 1/tan(πx) | 45.0ᵖ / 7.0ᵖ | — | `_p0`: 48.6 / 6.3 | — |  |
| **[`csc`](csc.md)** | 1/sin(x) | 83.8ᵖ / 18.3ᵖ | — | `_p0`: 84.5 / 17.7 | — |  |
| **[`cscf`](cscf.md)** | 1/sin(x) | 56.6ᵖ / 9.1ᵖ | 55.3 / 8.2 | `_p0`: 55.3 / 8.2 | 70.3 / 9.4 | [`cscf_cell`](../Mathri/Special/Csc/F32/CR/TMD.lean#L302) |
| **[`csch`](sech.md)** | 1/sinh(x) | — | — | `_p0`: 104 / 21.7 | — |  |
| **[`cschf`](sech.md)** | 1/sinh(x) | — | 70.5 / 18.1 | `_p0`: 70.5 / 18.1 | 85.8 / 19.8 | [`cschf_cell`](../Mathri/Special/Sech/F32/CR/TMD.lean#L94) |
| **[`dawson`](dawson.md)** | e<sup>-x²</sup>·∫₀ˣ e<sup>t²</sup> dt | 61.5ᵏ / 31.1ᵏ | — | `_p4`: 84.6 / 16.0 | — |  |
| **[`dawsonf`](dawsonf.md)** | e<sup>-x²</sup>·∫₀ˣ e<sup>t²</sup> dt | 59.5ᵏ / 25.3ᵏ | 86.0 / 17.0 | `_p0`: 86.0 / 17.0 | 100 / 19.1 | [`dawsonf_cell`](../Mathri/Special/Dawson/F32/CR/TMD.lean#L74) |
| **[`digamma`](digamma.md)** | Γ′(x)/Γ(x) | 119ᵖ / 46.8ᵖ | — | `_p0` (x < 0: 1 ulp or 2<sup>-53</sup>): 67.4 / 26.7 | — |  |
| **[`digammaf`](digamma.md)** | Γ′(x)/Γ(x) | 83.0ᵖ / 29.4ᵖ | — | `_p0`: 73.2 / 28.9 | — |  |
| **[`dilog`](dilog.md)** | Re Li₂(x) | 341ˢ / 271ˢ | — | `_p0`: 54.0 / 12.9 | — |  |
| **[`dilogf`](dilogf.md)** | Re Li₂(x) | 346ˢ / 273ˢ | — | `_p0`: 225 / 69.8 | — |  |
| **[`ellint_1`](ellint64.md)** | F(k, φ), modulus k | 275ˢ / 223ˢ | — | `_p0`: 416 / 263 | — |  |
| **[`ellint_1f`](ellint_1.md)** | F(k, φ), modulus k | 279ˢ / 222ˢ | — | `_p0`: 115 / 35.5 | — |  |
| **[`ellint_2`](ellint64.md)** | E(k, φ), modulus k | 435ˢ / 360ˢ | — | `_p0`: 465 / 333 | — |  |
| **[`ellint_2f`](ellint_2.md)** | E(k, φ), modulus k | 437ˢ / 361ˢ | — | `_p0`: 152 / 55.9 | — |  |
| **[`ellint_3`](ellint_3.md)** | Π(ν, φ, k), modulus k | 508ˢ / 452ˢ | — | `_p0k`: 516 / 430 | — |  |
| **[`ellint_3f`](ellint_3.md)** | Π(ν, φ, k), modulus k | 512ˢ / 452ˢ | — | `_p0k`: 205 / 143 | — |  |
| **[`entr`](entr.md)** | -x·log(x) | — | — | `_p0`: 210 / 87.3 | — |  |
| **[`entrf`](entrf.md)** | -x·log(x) | — | — | `_p0`: 78.7 / 45.8 | — |  |
| **[`erfcinv`](erfcinv.md)** | the inverse of erfc | 184ᵖ / 81.2ᵖ | — | `_p2`: 148 / 29.2 | — |  |
| **[`erfcinvf`](erfcinv.md)** | the inverse of erfc | 73.0ᵖ / 25.1ᵖ | 160 / 34.2 | `_p0`: 160 / 34.2 | 175 / 37.4 | [`erfcinvf_cell`](../Mathri/Special/Erfcinv/F32/CR/TMD.lean#L78) |
| **[`erfcx`](erfcx.md)** | e<sup>x²</sup>·erfc(x) | 112ˢ / 42.1ˢ | — | `_p3`: 131 / 52.1 | — |  |
| **[`erfcxf`](erfcxf.md)** | e<sup>x²</sup>·erfc(x) | 53.1ᵖ / 21.5ᵖ | 90.5 / 28.8 | `_p0`: 90.5 / 28.8 | 104 / 31.0 | [`erfcxf_cell`](../Mathri/Special/Erfcx/F32/CR/TMD.lean#L112) |
| **[`erfi`](erfi.md)** | 2/√π·∫₀ˣ e<sup>t²</sup> dt | — | — | `_p5`: 86.6 / 23.1 | — |  |
| **[`erfif`](erfif.md)** | 2/√π·∫₀ˣ e<sup>t²</sup> dt | — | 88.8 / 19.6 | `_p0`: 88.8 / 19.6 | 102 / 21.4 | [`erfif_cell`](../Mathri/Special/Erfi/F32/CR/TMD.lean#L165) |
| **[`erfinv`](erfinv.md)** | the inverse of erf | 170ᵖ / 72.5ᵖ | — | `_p2`: 150 / 31.8 | — |  |
| **[`erfinvf`](erfinv.md)** | the inverse of erf | 65.2ᵖ / 19.1ᵖ | 162 / 37.1 | `_p0`: 162 / 37.1 | 178 / 40.6 | [`erfinvf_cell`](../Mathri/Special/Erfinv/F32/CR/TMD.lean#L42) |
| **[`expint`](expint.md)** | Ei(x) | 219ˢ / 88.9ˢ | — | `_p0`: 62.4 / 18.9 | — |  |
| **[`expintf`](expintf.md)** | Ei(x) | 225ˢ / 91.0ˢ | — | `_p0`: 218 / 78.9 | — |  |
| **[`expint_e1`](expint_e1.md)** | E₁(x) | 216ˢ / 89.0ˢ | — | `_p0`: 50.1 / 13.5 | — |  |
| **[`expint_e1f`](expint_e1f.md)** | E₁(x) | 222ˢ / 91.4ˢ | — | `_p0`: 149 / 38.5 | — |  |
| **[`expmx2`](expmx2.md)** | e<sup>-x²</sup> | 216ᵏ / 109ᵏ | — | `_p0`: 75.7 / 13.5 | — |  |
| **[`expmx2f`](expmx2.md)** | e<sup>-x²</sup> | — | 56.0 / 7.3 | `_p0`: 56.0 / 7.3 | 71.1 / 9.4 | [`expmx2f_cell`](../Mathri/Special/Expmx2/F32/CR/TMD.lean#L49) |
| **[`exprel`](exprel.md)** | (e<sup>x</sup>-1)/x | 82.0ˢ / 26.3ˢ | — | `_p3`: 76.3 / 23.2 | — |  |
| **[`exprelf`](exprel.md)** | (e<sup>x</sup>-1)/x | 88.8ˢ / 28.3ˢ | — | `_p0`: 104 / 26.7 | — |  |
| **[`expx2`](expx2.md)** | e<sup>x²</sup> | 216ᵏ / 105ᵏ | — | `_p0`: 72.8 / 12.7 | — |  |
| **[`expx2f`](expx2.md)** | e<sup>x²</sup> | 204ᵏ / 77.2ᵏ | 52.9 / 7.1 | `_p0`: 52.9 / 7.1 | 68.0 / 10.0 | [`expx2f_cell`](../Mathri/Special/Expx2/F32/CR/TMD.lean#L43) |
| **[`fresnel_c`](fresnel.md)** | ∫₀ˣ cos(πt²/2) dt | 50.2ᵏ / 34.0ᵏ | — | `_p0`: 59.5 / 17.8 | — |  |
| **[`fresnel_cf`](fresnelf.md)** | ∫₀ˣ cos(πt²/2) dt | 45.1ᵏ / 21.0ᵏ | — | `_p0`: 89.1 / 27.4 | — |  |
| **[`fresnel_s`](fresnel.md)** | ∫₀ˣ sin(πt²/2) dt | 48.8ᵏ / 34.0ᵏ | — | `_p0`: 60.4 / 17.9 | — |  |
| **[`fresnel_sf`](fresnelf.md)** | ∫₀ˣ sin(πt²/2) dt | 45.0ᵏ / 21.0ᵏ | — | `_p0`: 88.9 / 27.4 | — |  |
| **[`gamma_p`](gammainc.md)** | P(a, x) = γ(a, x)/Γ(a) | 458ᵏ / 446ᵏ | — | `_p3`: 211 / 154 | — |  |
| **[`gamma_pf`](gammainc.md)** | P(a, x) = γ(a, x)/Γ(a) | 252ᵖ / 210ᵖ | — | `_p0`: 184 / 109 | — |  |
| **[`gamma_q`](gammainc.md)** | Q(a, x) = 1 − P(a, x) | 458ᵏ / 446ᵏ | — | `_p3`: 208 / 165 | — |  |
| **[`gamma_qf`](gammainc.md)** | Q(a, x) = 1 − P(a, x) | 255ᵖ / 210ᵖ | — | `_p0`: 251 / 122 | — |  |
| **[`gd`](gd64.md)** | atan(sinh(x)), the Gudermannian | — | — | `_p0`: 95.8 / 20.1 | — |  |
| **[`gdf`](gd.md)** | atan(sinh(x)), the Gudermannian | — | — | `_p0`: 129 / 54.7 | — |  |
| **[`gelu`](gelu.md)** | x·Φ(x) | — | — | `_p5`: 110 / 37.2 | — |  |
| **[`geluf`](geluf.md)** | x·Φ(x) | — | 90.3 / 17.0 | `_p0`: 90.3 / 17.0 | 110 / 24.0 | [`geluf_cell`](../Mathri/Special/Gelu/F32/CR/TMD.lean#L128) |
| **[`hypot3`](hypot3.md)** | √(x²+y²+z²) | 47.2ˢ / 19.0ˢ | — | `_p0`: 55.0 / 6.0 | — |  |
| **[`hypot3f`](hypot3.md)** | √(x²+y²+z²) | 33.0ᵖ / 6.0ᵖ | 34.0 / 5.2 | `_p0`: 34.0 / 5.2 | 76.5 / 16.5 | — |
| **[`i0`](besselin.md)** | I<sub>0</sub>(x) | 111ᵖ / 36.8ᵖ | — | `_p0`: 58.9 / 14.8 | — |  |
| **[`i0f`](besseli.md)** | I₀(x) | 50.1ᵖ / 16.8ᵖ | 53.0 / 7.0 | `_p0`: 42.6 / 5.0 | 67.7 / 10.5 | [`i0f_cell`](../Mathri/Special/BesselI/F32/CR/TMD.lean#L213) |
| **[`i0e`](besselin.md)** | e<sup>-\|x\|</sup>·I<sub>0</sub>(x) | 121ᵖ / 40.7ˢ | — | `_p0`: 48.1 / 9.1 | — |  |
| **[`i0ef`](besselin.md)** | e<sup>-\|x\|</sup>·I<sub>0</sub>(x) | 62.3ᵖ / 18.7ᵖ | — | `_p0`: 43.4 / 6.2 | — |  |
| **[`i1`](besselin.md)** | I<sub>1</sub>(x) | 103ˢ / 34.1ˢ | — | `_p0`: 65.2 / 16.6 | — |  |
| **[`i1f`](besseli.md)** | I₁(x) | 52.5ᵖ / 8.0ᵖ | 52.6 / 7.0 | `_p0`: 43.3 / 5.0 | 67.8 / 10.7 | [`i1f_cell`](../Mathri/Special/BesselI/F32/CR/TMD.lean#L216) |
| **[`i1e`](besselin.md)** | e<sup>-\|x\|</sup>·I<sub>1</sub>(x) | 128ˢ / 39.3ˢ | — | `_p0`: 52.7 / 10.1 | — |  |
| **[`i1ef`](besselin.md)** | e<sup>-\|x\|</sup>·I<sub>1</sub>(x) | 55.7ᵖ / 11.8ᵖ | — | `_p0`: 45.9 / 6.5 | — |  |
| **[`i2`](besselin.md)** | I<sub>2</sub>(x) | 132ᵖ / 76.1ᵖ | — | `_p0`: 65.2 / 17.3 | — |  |
| **[`i2f`](besselin.md)** | I<sub>2</sub>(x) | 46.5ᵖ / 8.0ᵖ | — | `_p0`: 53.5 / 11.0 | — |  |
| **[`invgd`](invgd64.md)** | asinh(tan(x)), its inverse | — | — | `_p0`: 104 / 33.2 | — |  |
| **[`invgdf`](invgd.md)** | asinh(tan(x)), its inverse | — | — | `_p0`: 168 / 43.0 | — |  |
| **[`ivf`](iv.md)** | I<sub>v</sub>(x), v real | — | — | `_p0k` | — |  |
| **[`j0`](besselj.md)** | J<sub>0</sub>(x) | 43.7ᵃ / 12.0ᵐ | — | `_p0`: 54.6 / 17.1 | — |  |
| **[`j0f`](besselj.md)** | J<sub>0</sub>(x) | 30.1ᵏ / 10.0ᵐᵏ | — | `_p0`: 50.9 / 8.4 | — |  |
| **[`j1`](besselj.md)** | J<sub>1</sub>(x) | 39.6ᵃ / 9.0ᵃ | — | `_p0`: 58.6 / 17.7 | — |  |
| **[`j1f`](besselj.md)** | J<sub>1</sub>(x) | 30.0ᵏ / 8.0ᵐ | — | `_p0`: 53.5 / 9.1 | — |  |
| **[`jincpi`](jincpi.md)** | 2·J<sub>1</sub>(πx)/(πx) | 117ᵖ / 47.9ᵖ | — | `_p0`: 72.7 / 16.9 | — |  |
| **[`jincpif`](jincpi.md)** | 2·J<sub>1</sub>(πx)/(πx) | 52.1ᵖ / 14.3ᵖ | — | `_p0`: 71.3 / 11.8 | — |  |
| **[`jnf`](jn.md)** | J<sub>n</sub>(x), n an `int` | — | — | `_p0k` | — |  |
| **[`k0`](besselk.md)** | K<sub>0</sub>(x) | 154ˢ / 77.4ˢ | — | `_p0`: 62.4 / 18.4 | — |  |
| **[`k0f`](besselk.md)** | K<sub>0</sub>(x) | 62.1ᵖ / 19.8ᵖ | — | `_p0`: 60.4 / 17.5 | — |  |
| **[`k0e`](besselk.md)** | e<sup>x</sup>·K<sub>0</sub>(x) | 142ˢ / 59.5ˢ | — | `_p0`: 56.0 / 14.1 | — |  |
| **[`k0ef`](besselk.md)** | e<sup>x</sup>·K<sub>0</sub>(x) | 58.7ᵖ / 20.6ᵖ | — | `_p0`: 52.6 / 15.7 | — |  |
| **[`k1`](besselk.md)** | K<sub>1</sub>(x) | 161ᵖ / 81.8ˢ | — | `_p0`: 62.1 / 18.3 | — |  |
| **[`k1f`](besselk.md)** | K<sub>1</sub>(x) | 66.0ᵖ / 20.3ᵖ | — | `_p0`: 61.0 / 17.9 | — |  |
| **[`k1e`](besselk.md)** | e<sup>x</sup>·K<sub>1</sub>(x) | 153ˢ / 63.1ˢ | — | `_p0`: 56.5 / 14.3 | — |  |
| **[`k1ef`](besselk.md)** | e<sup>x</sup>·K<sub>1</sub>(x) | 63.9ᵖ / 20.9ᵖ | — | `_p0`: 53.0 / 16.5 | — |  |
| **[`k2`](besselk.md)** | K<sub>2</sub>(x) | 192ᵏ / 143ᵏ | — | `_p0`: 79.4 / 26.4 | — |  |
| **[`k2f`](besselk.md)** | K<sub>2</sub>(x) | 69.6ᵖ / 26.3ᵖ | — | `_p0`: 60.4 / 17.9 | — |  |
| **[`kl_div`](kl_div.md)** | x·log(x/y)-x+y | — | — | `_p0`: 84.1 / 22.0 | — |  |
| **[`kl_divf`](kl_div.md)** | x·log(x/y)-x+y | — | — | `_p0`: 54.0 / 9.8 | — |  |
| **[`kvf`](iv.md)** | K<sub>v</sub>(x), v real | — | — | `_p0k` | — |  |
| **[`lambertw0`](lambertw0.md)** | W₀(x) | 580ˢ / 405ˢ | — | `_p0`: 86.8 / 25.6 | — |  |
| **[`lambertw0f`](lambertw0f.md)** | W₀(x) | 586ˢ / 407ˢ | — | `_p0`: 164 / 39.7 | — |  |
| **[`lambertwm1`](lambertwm1.md)** | W<sub>-1</sub>(x) | 318ˢ / 197ˢ | — | `_p0`: 92.8 / 27.8 | — |  |
| **[`lambertwm1f`](lambertwm1f.md)** | W<sub>-1</sub>(x) | 326ˢ / 200ˢ | — | `_p0`: 165 / 37.2 | — |  |
| **[`lbeta`](lbeta.md)** | log B(a, b), a, b > 0 | 196ᵖ / 110ᵖ | — | `_p0` (1 ulp or 2<sup>-53</sup>): 99.6 / 61.1 | — |  |
| **[`lbetaf`](lbeta.md)** | log B(a, b), a, b > 0 | 86.1ᵖ / 63.8ᵖ | — | `_p0` (1 ulp or 2<sup>-51</sup>): 106 / 61.4 | — |  |
| **[`log1mexp`](exprel.md)** | log(1-e<sup>x</sup>) | — | — | `_p3`: 155 / 49.9 | — |  |
| **[`log1mexpf`](exprel.md)** | log(1-e<sup>x</sup>) | — | 167 / 53.8 | `_p0`: 168 / 55.5 | 183 / 57.4 | [`log1mexpf_cell`](../Mathri/Special/Exprel/F32/CR/TMD.lean#L152) |
| **[`log1pexp`](logistic.md)** | log(1+e<sup>x</sup>) | 113ˢ / 42.5ˢ | — | `_p2`: 162 / 53.7 | — |  |
| **[`log1pexpf`](logistic.md)** | log(1+e<sup>x</sup>) | 119ˢ / 45.4ˢ | 168 / 54.5 | `_p0`: 168 / 54.5 | 183 / 58.3 | [`log1pexpf_cell`](../Mathri/Special/Logistic/F32/CR/TMD.lean#L168) |
| **[`log1pmx`](log1pmx.md)** | log(1+x)-x | 80.2ᵖ / 19.2ᵖ | — | `_p0`: 68.0 / 18.1 | — |  |
| **[`log1pmxf`](exprel.md)** | log(1+x)-x | 48.2ᵖ / 7.7ᵖ | — | `_p0`: 119 / 38.8 | — |  |
| **[`log_ndtr`](log_ndtr.md)** | log Φ(x) | — | — | `_p5`: 235 / 96.8 | — |  |
| **[`log_ndtrf`](log_ndtrf.md)** | log Φ(x) | — | — | `_p0`: 204 / 70.4 | — |  |
| **[`logaddexp`](logaddexp64.md)** | log(e<sup>x</sup>+e<sup>y</sup>) | — | — | `_p0` (1 ulp + 2<sup>-183</sup>·\|max(x, y)\|): 141 / 74.6 | — |  |
| **[`logaddexpf`](logaddexpf.md)** | log(e<sup>x</sup>+e<sup>y</sup>) | — | — | `_p0`: 120 / 43.5 | — | [`logaddexpf_zero`](../Mathri/Special/Logaddexp/F32/P0/TMD.lean#L27) (for `_p0`) |
| **[`logcosh`](logcosh64.md)** | log(cosh(x)) | 125ˢ / 32.4ˢ | — | `_p0`: 87.7 / 26.5 | — |  |
| **[`logcoshf`](logcosh.md)** | log(cosh(x)) | 131ˢ / 34.2ˢ | — | `_p0`: 131 / 37.5 | — |  |
| **[`logistic`](logistic.md)** | 1/(1+e<sup>-x</sup>) | 68.8ᵖ / 12.2ᵖ | — | `_p2`: 79.7 / 12.6 | — |  |
| **[`logisticf`](logistic.md)** | 1/(1+e<sup>-x</sup>) | 53.1ᵖ / 6.6ᵖ | 105 / 27.1 | `_p0`: 105 / 27.1 | 121 / 29.4 | [`logisticf_cell`](../Mathri/Special/Logistic/F32/CR/TMD.lean#L165) |
| **[`logit`](logistic.md)** | log(x/(1-x)) | 92.9ᵖ / 36.1ᵖ | — | `_p2`: 129 / 42.6 | — |  |
| **[`logitf`](logistic.md)** | log(x/(1-x)) | 49.9ᵖ / 10.4ᵖ | 137 / 43.8 | `_p0`: 137 / 43.8 | 153 / 45.6 | [`logitf_cell`](../Mathri/Special/Logistic/F32/CR/TMD.lean#L171) |
| **[`ndtr`](ndtr.md)** | Φ(x), the normal distribution function | 67.3ᵏ / 34.0ᵏ | — | `_p5`: 93.3 / 33.8 | — |  |
| **[`ndtrf`](ndtr.md)** | Φ(x), the normal distribution function | 70.2ᵏ / 31.2ᵏ | 93.7 / 29.8 | `_p0`: 93.7 / 29.8 | 109 / 31.8 | [`ndtrf_cell`](../Mathri/Special/Ndtr/F32/CR/TMD.lean#L123) |
| **[`ndtri`](ndtri.md)** | the inverse of Φ | 70.5ˢ / 14.8ˢ | — | `_p3`: 160 / 32.0 | — |  |
| **[`ndtrif`](ndtri.md)** | the inverse of Φ | 77.7ˢ / 16.9ˢ | 167 / 35.7 | `_p0`: 167 / 35.7 | 183 / 39.3 | [`ndtrif_cell`](../Mathri/Special/Ndtri/F32/CR/TMD.lean#L77) |
| **[`npdf`](npdf.md)** | e<sup>-x²/2</sup>/√(2π) | 84.6ˢ / 31.5ˢ | — | `_p0`: 81.5 / 16.2 | — |  |
| **[`npdff`](npdf.md)** | e<sup>-x²/2</sup>/√(2π) | 71.7ˢ / 21.0ˢ | 62.0 / 7.9 | `_p0`: 62.0 / 7.9 | 77.0 / 10.1 | [`npdff_cell`](../Mathri/Special/Npdf/F32/CR/TMD.lean#L47) |
| **[`powm1`](powm1.md)** | x<sup>y</sup>-1 | 120ᵖ / 42.3ᵖ | — | `_p0`: 105 / 34.8 | — |  |
| **[`powm1f`](powm1.md)** | x<sup>y</sup>-1 | 112ᵖ / 18.5ᵖ | — | `_p0`: 72.8 / 11.1 | — |  |
| **[`rcbrt`](rcbrt.md)** | 1/∛x | 76.0ᵖ / 9.4ᵖ | — | `_p0`: 38.9 / 6.3 | — |  |
| **[`rcbrtf`](rcbrt.md)** | 1/∛x | 52.3ᵖ / 7.7ᵖ | — | `_p0`: 40.7 / 6.0 | — |  |
| **[`rel_entr`](rel_entr.md)** | x·log(x/y) | — | — | `_p0`: 78.9 / 18.1 | — |  |
| **[`rel_entrf`](rel_entr.md)** | x·log(x/y) | — | — | `_p0`: 51.8 / 9.4 | — |  |
| **[`rerf`](rerf.md)** | 1/erf(x) | 85.2ᵖ / 26.0ᵖ | — | `_p0`: 70.6 / 12.9 | — |  |
| **[`rerff`](rerf.md)** | 1/erf(x) | 55.1ᵖ / 7.0ᵖ | 46.2 / 8.0 | `_p0`: 46.2 / 8.0 | 65.4 / 9.4 | [`rerff_cell`](../Mathri/Special/Rerf/F32/CR/TMD.lean#L63) |
| **[`rgamma`](rgamma.md)** | 1/Γ(x) | 148ᵏ / 45.1ᵏ | — | `_p2`: 225 / 92.9 | — |  |
| **[`rgammaf`](rgamma.md)** | 1/Γ(x) | 125ᵏ / 37.9ᵏ | — | `_p0`: 230 / 95.0 | — |  |
| **[`riemann_zeta`](riemann_zeta.md)** | ζ(s) | 281ˢ / 153ˢ | — | `_p0`: 70.8 / 22.1 | — |  |
| **[`riemann_zetaf`](riemann_zeta.md)** | ζ(s) | 287ˢ / 156ˢ | — | `_p0`: 50.4 / 10.0 | — |  |
| **[`sec`](sec.md)** | 1/cos(x) | 82.7ᵖ / 18.3ᵖ | — | `_p0`: 85.9 / 18.0 | — |  |
| **[`secf`](secf.md)** | 1/cos(x) | 57.9ᵖ / 9.3ᵖ | 56.6 / 9.0 | `_p0`: 56.6 / 9.0 | 71.3 / 9.5 | [`secf_cell`](../Mathri/Special/Sec/F32/CR/TMD.lean#L286) |
| **[`sech`](sech.md)** | 1/cosh(x) | — | — | `_p0`: 103 / 21.7 | — |  |
| **[`sechf`](sech.md)** | 1/cosh(x) | — | 66.0 / 15.4 | `_p0`: 66.0 / 15.4 | 80.9 / 17.0 | [`sechf_cell`](../Mathri/Special/Sech/F32/CR/TMD.lean#L91) |
| **[`shi`](shi.md)** | Shi(x) | 224ᵏ / 149ˢ | — | `_p0`: 57.8 / 13.6 | — |  |
| **[`shif`](shif.md)** | ∫₀ˣ sinh(t)/t dt | 140ᵏ / 116ᵏ | — | `_p0`: 142 / 20.8 | — |  |
| **[`si`](si.md)** | Si(x) | 82.9ᵏ / 36.9ˢ | — | `_p0`: 54.6 / 13.6 | — |  |
| **[`sif`](si.md)** | Si(x) | 57.3ᵏ / 38.3ˢ | — | `_p0`: 60.6 / 14.5 | — |  |
| **[`silu`](silu.md)** | x/(1+e<sup>-x</sup>) | — | — | `_p3`: 55.9 / 7.5 | — |  |
| **[`siluf`](siluf.md)** | x/(1+e<sup>-x</sup>) | — | 68.4 / 9.2 | `_p0`: 68.4 / 9.2 | 87.2 / 17.9 | [`siluf_cell`](../Mathri/Special/Silu/F32/CR/TMD.lean#L207) |
| **[`sinc`](sinc.md)** | sin(x)/x | 90.6ᵖ / 18.2ᵖ | — | `_p0`: 90.6 / 18.9 | — |  |
| **[`sincf`](sinc.md)** | sin(x)/x | 56.1ᵖ / 9.1ᵖ | — | `_p0`: 50.4 / 9.0 | — |  |
| **[`sincos`](sincos.md)** | sin(x) and cos(x) at once | 63.2ᵖ / 21.1ᶜᵖ | — | `_p0`: 37.6 / 8.8 | — |  |
| **[`sincosf`](sincos.md)** | sin(x) and cos(x) at once | 41.5ᵃ / 10.7ᵖ | — | `_p0`: 35.1 / 8.8 | — |  |
| **[`sincospi`](sincospi.md)** | sin(πx) and cos(πx) at once | 50.1ᵃ / 14.9ᵖ | — | `_p0`: 40.5 / 10.0 | — |  |
| **[`sincospif`](sincospi.md)** | sin(πx) and cos(πx) at once | 41.5ᵖ / 7.2ᵖ | — | `_p0`: 30.7 / 9.1 | — |  |
| **[`sincpi`](sincpi.md)** | sin(πx)/(πx) | 63.4ᵖ / 14.3ᵖ | — | `_p0`: 123 / 32.3 | — |  |
| **[`sincpif`](sincpi.md)** | sin(πx)/(πx) | 51.7ᵖ / 7.0ᵖ | 132 / 34.4 | `_p0`: 101 / 21.3 | 152 / 38.5 | [`sincpif_tmd`](../Mathri/Special/Sincpi/F32/CR/TMD.lean#L45), [`sincpif_in_tmd`](../Mathri/Special/Sincpi/F32/CR/TMD.lean#L49) |
| **[`sind`](sind.md)** | sin(πx/180) | 120ᵏ / 59.2ᵏ | — | `_p0`: 99.8 / 16.1 | — |  |
| **[`sindf`](sindf.md)** | sin(πx/180) | 89.3ᵏ / 28.8ᵏ | 89.3 / 10.7 | `_p0`: 90.6 / 10.5 | 114 / 21.2 | [`sindf_tmd`](../Mathri/Special/Deg/F32/CR/TMD.lean#L349), [`sindf_in_tmd`](../Mathri/Special/Deg/F32/IN/TMD.lean#L91) |
| **[`sinhc`](sinhc.md)** | sinh(x)/x | — | — | `_p0`: 100 / 25.7 | — |  |
| **[`sinhcf`](sinhc.md)** | sinh(x)/x | — | 112 / 28.6 | `_p0`: 68.2 / 11.1 | 128 / 32.9 | [`sinhcf_tmd`](../Mathri/Special/Sinhc/F32/CR/TMD.lean#L39), [`sinhcf_in_tmd`](../Mathri/Special/Sinhc/F32/CR/TMD.lean#L43) |
| **[`sinmx`](sinmx.md)** | sin(x)-x | 78.5ᵖ / 21.1ᵖ | — | `_p0`: 34.4 / 6.1 | — |  |
| **[`sinmxf`](sinmx.md)** | sin(x)-x | 49.7ᵖ / 8.9ᵖ | — | `_p0`: 38.0 / 5.1 | — |  |
| **[`softmax2`](softmax2.md)** | e<sup>x</sup>/(e<sup>x</sup>+e<sup>y</sup>) | — | — | `_p0`: 159 / 67.4 | — |  |
| **[`softmax2f`](softmax2f.md)** | e<sup>x</sup>/(e<sup>x</sup>+e<sup>y</sup>) | — | — | `_p0`: 58.3 / 7.4 | — |  |
| **[`sqrt1pm1`](exprel.md)** | √(1+x)-1 | 47.3ᵖ / 9.3ᵖ | — | `_p2`: 44.1 / 15.3 | — |  |
| **[`sqrt1pm1f`](exprel.md)** | √(1+x)-1 | 30.2ᵖ / 6.3ᵖ | — | `_p0`: 49.5 / 14.9 | — |  |
| **[`tand`](sind.md)** | tan(πx/180) | 128ᵏ / 60.8ᵏ | — | `_p0`: 133 / 43.2 | — |  |
| **[`tandf`](sindf.md)** | tan(πx/180) | 92.0ᵏ / 27.1ᵏ | 101 / 14.2 | `_p0`: 101 / 14.2 | 126 / 23.6 | [`tandf_tmd`](../Mathri/Special/Deg/F32/CR/TMD.lean#L355), [`tandf_in_tmd`](../Mathri/Special/Deg/F32/IN/TMD.lean#L97) |
| **[`trigamma`](trigamma.md)** | the derivative of digamma | 122ˢ / 32.1ˢ | — | `_p0`: 52.6 / 20.2 | — |  |
| **[`trigammaf`](trigammaf.md)** | the derivative of digamma | 59.5ᵖ / 18.9ᵖ | — | `_p0`: 68.5 / 15.7 | — |  |
| **[`xlog1py`](xlog1py.md)** | x·log(1+y) | — | — | `_p0`: 118 / 97.6 | — |  |
| **[`xlog1pyf`](xlog1pyf.md)** | x·log(1+y) | — | — | `_p0`: 71.1 / 70.5 | — |  |
| **[`xlogy`](xlogy.md)** | x·log(y) | — | — | `_p0`: 117 / 96.7 | — |  |
| **[`xlogyf`](xlogyf.md)** | x·log(y) | — | — | `_p0`: 59.5 / 56.1 | — |  |
| **[`y0`](besselj.md)** | Y<sub>0</sub>(x) | 62.1ᵐ / 30.9ᵐ | — | `_p0`: 73.1 / 24.1 | — |  |
| **[`y0f`](besselj.md)** | Y<sub>0</sub>(x) | 51.7ᵖ / 16.2ᵖ | — | `_p0`: 56.1 / 16.5 | — |  |
| **[`y1`](besselj.md)** | Y<sub>1</sub>(x) | 65.5ᵐ / 27.0ᵐ | — | `_p0`: 71.8 / 24.4 | — |  |
| **[`y1f`](besselj.md)** | Y<sub>1</sub>(x) | 53.3ᵖ / 15.9ᵖ | — | `_p0`: 56.4 / 16.9 | — |  |
| **[`ynf`](jn.md)** | Y<sub>n</sub>(x), n an `int` | — | — | `_p0k` | — |  |
| **[`zeta`](zeta.md)** | Σ(n+q)<sup>-s</sup> from n = 0, the Hurwitz ζ(s, q), s > 1 and q > 0 | 339ˢ / 335ˢ | — | `_p0`: 140 / 134 | — |  |
| **[`zetaf`](zeta.md)** | Σ(n+q)<sup>-s</sup> from n = 0, the Hurwitz ζ(s, q), s > 1 and q > 0 | 342ˢ / 337ˢ | — | `_p0`: 82.1 / 67.5 | — |  |
