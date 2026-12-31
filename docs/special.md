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
| `gamma_p_invf(a, p)`, `gamma_q_invf(a, q)` | the x with P(a, x) = p, with Q(a, x) = q | Boost `gamma_p_inv`, `gamma_q_inv`; SciPy `gammaincinv`, `gammainccinv`; Cephes `igami(a, q)` is `gamma_q_inv`. GSL `cdf_gamma_Pinv`, `Qinv` take p first and a scale |
| `betainc_reg(a, b, x)` | the regularized I<sub>x</sub>(a, b) | SciPy `betainc`, Cephes `incbet`, Boost `ibeta(a, b, x)` |
| `betainc_reg_invf(a, b, p)`, `betaincc_reg_invf(a, b, q)` | the x with I<sub>x</sub>(a, b) = p, with 1 − I<sub>x</sub>(a, b) = q | SciPy `betaincinv`, `betainccinv`; Boost `ibeta_inv`, `ibetac_inv`; Cephes `incbi` is `betainc_reg_inv`. GSL `cdf_beta_Pinv`, `Qinv` take p first |
| `comp_ellint_1(k)`, `ellint_1(k, φ)`, … | K, E, Π and the incomplete F, E, Π in the **modulus** k, arguments in the order of C++17 | GSL and Boost take k too; SciPy `ellipk(m)`, `ellipkinc(φ, m)`, … the **parameter** m = k²; Cephes `ellpk` takes 1 − m |
| `ellint_3(k, ν, φ)`, `comp_ellint_3(k, ν)` | ∫ dθ / ((1 − **ν** sin²θ)√(1 − k² sin²θ)) | the sign of C++ and Boost; GSL has 1 **+** n sin²θ: n = −ν |
| `expint(x)`, `expint_e1(x)` | Ei(x); E₁(x) = −Ei(−x) for x > 0 | C++ `expint` is Ei; SciPy `expi`, `exp1`; Boost `expint(x)`, `expint(1, x)` |
| `dilog(x)` | Re Li₂(x) | GSL `dilog`; Cephes and SciPy `spence(z)` is Li₂(1 − z) |
| `si`, `ci`, `shi`, `chi` | ∫₀ˣ sin t/t dt, γ + log x + ∫₀ˣ (cos t − 1)/t dt, and the hyperbolic ones | GSL `Si`, `Ci`, `Shi`, `Chi`; Cephes and SciPy `sici`, `shichi` return two |
| `fresnel_s`, `fresnel_c` | ∫₀ˣ sin(**π**t²/**2**) dt, ∫₀ˣ cos(**π**t²/**2**) dt | Cephes `fresnl`, SciPy `fresnel` alike; some books have sin t² |
| `jn(n, x)`, `yn(n, x)`, `j0`, `j1`, `y0`, `y1` | the Bessel functions J, Y; the order `n` is an `int` and comes first | POSIX (XSI) `jn`, `yn`, `j0`, …, in `double` only; `jnf`, `ynf` in glibc and musl |
| `i0`, `i1`, `i2`, `k0`, `k1`, `k2` | the modified ones, I, K | those with `e` are scaled: `i0e(x)` = e<sup>-\|x\|</sup>I₀(x), `k0e(x)` = e<sup>x</sup>K₀(x) |
| `jvf(v, x)`, `yvf(v, x)` | J, Y of a real order `v` with \|v\| ≤ 2²⁴ (NaN beyond), which comes first and may be negative | C++17 `cyl_bessel_j`, `cyl_neumann`, for v ≥ 0; GSL `Jnu`, `Ynu`; SciPy `jv`, `yv` |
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

Functions have it whose zeros or poles the arguments can come near without a known bound: next to one, κ grows without limit, and a plain `_pN` would have to state how near. Away from them κ is mostly small for `ellint_3`, `lbeta` and `logaddexp`, and the promise is nearly that of `_pN`. It is not small for the Bessel functions at a large argument or order: κ is about |*x*| for `jn` at a large *x*. An integer argument is exact and is not in κ. The complex functions' `_pnNk` ([complex.md](complex.md#accuracy)) is alike, with a κ given for each function.

## The accuracy `_pNa`

A name that ends in `_pNa` promises an error of at most 2<sup>N</sup> ulp or 2<sup>N</sup> *u* *A*(*x*), whichever is larger, where *A* is the amplitude of the function and *u* is 2<sup>−24</sup> in binary32 and 2<sup>−53</sup> in binary64. It is for functions that oscillate about zero, whose zeros the arguments can come near without a known bound. The second term is about an ulp of the values between two zeros, so that the promise is weaker than that of `_pN` only next to a zero, where the error is still small beside the function's swings. Unlike `_pNk` it does not grow with the argument.

Only `ci` has it, with *A* = 1/*x* for 8 ≤ *x* < 2<sup>120</sup>; for every other *x* its promise is in ulps alone ([ci.md](ci.md)).

## The functions

Most of these functions are not in ISO C. The timings are as in the README, latency / throughput in core cycles of an Apple M4 on typical inputs ([timings.md](timings.md)), and **Best libm** is the better of its two libraries that have special functions, GSL (ˢ; for the binary32 functions too, its binary64 one rounded) and Cephes (ᵏ). More timings are on each function's page. The column `_pN` has the most accurate one; `Φ` is the distribution function of the standard normal law. Their axioms are not from CORE-MATH but state the outcome of our own searches through every binary32 input of a range, with MPFR (for `erfinvf`, `erfcinvf` and `ndtrif`, where the proved binary64 program leaves a doubt); the function's page describes the search, and `MathriTMD` does not prove them. `acotf` rests on those of `atan2f`. `logaddexpf` rests on an axiom of another kind, on how near 0 its result can come.

| Function | | Best libm | `_cr` | `_pN` from | `_in` | Assumptions |
|----------|-|-----------|-------|------------|-------|-------------|
| **[`acosd`](asind.md)** | 180·acos(x)/π | — | — | `_p0`: 72.0 / 16.8 | — |  |
| **[`acosdf`](asindf.md)** | acos(x)·180/π | — | — | `_p0`: 154 / 38.1 | — |  |
| **[`acot`](acot.md)** | atan(1/x) | — | — | `_p0`: 123 / 26.5 | — |  |
| **[`acotf`](acot.md)** | atan(1/x) | — | 103 / 18.9 | `_p0`: 103 / 18.9 | 116 / 22.7 | [`atan2f_tmd`](../Mathri/Atan2/F32/CR/TMD.lean#L40), [`atan2f_in_tmd`](../Mathri/Atan2/F32/IN/TMD.lean#L40) |
| **[`acoth`](acoth.md)** | atanh(1/x) | — | — | `_p0`: 110 / 29.8 | — |  |
| **[`acothf`](acoth.md)** | atanh(1/x) | — | — | `_p0`: 129 / 37.3 | — |  |
| **[`acsc`](acsc.md)** | asin(1/x) | — | — | `_p0`: 140 / 42.2 | — |  |
| **[`acscf`](acsc.md)** | asin(1/x) | — | — | `_p0`: 149 / 29.6 | — |  |
| **[`acsch`](acsch.md)** | asinh(1/x) | — | — | `_p0`: 114 / 39.0 | — |  |
| **[`acschf`](acsch.md)** | asinh(1/x) | — | — | `_p0`: 109 / 28.0 | — |  |
| **[`agm`](agm.md)** | the arithmetic–geometric mean of x and y | — | — | `_p6`: 241 / 74.3 | — |  |
| **[`agmf`](agm.md)** | the arithmetic–geometric mean of x and y | — | — | `_p0`: 172 / 34.9 | — |  |
| **[`asec`](asec.md)** | acos(1/x) | — | — | `_p0`: 142 / 50.0 | — |  |
| **[`asecf`](asec.md)** | acos(1/x) | — | 148 / 53.3 | `_p0`: 148 / 53.3 | 163 / 54.7 | [`asecf_cell`](../Mathri/Special/Asec/F32/CR/TMD.lean#L66) |
| **[`asech`](asech.md)** | acosh(1/x) | — | — | `_p0`: 119 / 43.7 | — |  |
| **[`asechf`](asech.md)** | acosh(1/x) | — | — | `_p0`: 126 / 32.0 | — |  |
| **[`asind`](asind.md)** | 180·asin(x)/π | — | — | `_p0`: 71.8 / 14.3 | — |  |
| **[`asindf`](asindf.md)** | asin(x)·180/π | — | — | `_p0`: 154 / 32.1 | — |  |
| **[`atand`](asind.md)** | 180·atan(x)/π | — | — | `_p0`: 60.2 / 9.0 | — |  |
| **[`atandf`](asindf.md)** | atan(x)·180/π | — | — | `_p0`: 100 / 20.6 | — |  |
| **[`beta`](beta64.md)** | Γ(a)Γ(b)/Γ(a+b) | 147ᵏ / 120ᵖ | — | `_p0`: 145 / 67.9 | — |  |
| **[`betaf`](beta.md)** | Γ(a)Γ(b)/Γ(a+b) | 112ᵏ / 68.3ᵖ | — | `_p0`: 331 / 247 | — |  |
| **[`betainc_reg`](betainc_reg.md)** | I<sub>x</sub>(a, b) | — | — | `_p3`: 1083 / 951 | — |  |
| **[`betainc_reg_invf`](betainc_reg_inv.md)** | the x with I<sub>x</sub>(a, b) = p | — | — | `_p0` | — |  |
| **[`betainc_regf`](betainc_reg.md)** | I<sub>x</sub>(a, b) | 333ᵖ / 313ᵖ | — | `_p0`: 296 / 203 | — |  |
| **[`betaincc_reg_invf`](betainc_reg_inv.md)** | the x with 1 − I<sub>x</sub>(a, b) = q | — | — | `_p0` | — |  |
| **[`cathetus`](cathetus.md)** | √(x²-y²) | 48.6ᵖ / 6.7ᵖ | — | `_p0`: 36.6 / 4.0 | — |  |
| **[`cathetusf`](cathetus.md)** | √(x²-y²) | 28.0ᵖ / 5.0ᵖ | 32.0 / 5.0 | `_p0`: 32.0 / 5.0 | 49.1 / 10.1 | — |
| **[`chi`](chi.md)** | Chi(x) | 254ᵏ / 174ˢ | — | `_p0`: 52.0 / 14.0 | — |  |
| **[`chif`](chi.md)** | Chi(x) | 191ᵏ / 116ᵏ | — | `_p0`: 58.6 / 16.0 | — |  |
| **[`ci`](ci.md)** | Ci(x) | 99.2ᵏ / 49.0ˢ | — | `_p0a`: 49.9 / 13.4 | — |  |
| **[`cif`](ci.md)** | Ci(x) | 110ᵏ / 52.5ˢ | — | `_p0a`: 55.9 / 13.8 | — |  |
| **[`comp_ellint_1`](comp_ellint_1.md)** | K(k), modulus k | 104ᵏ / 68.0ᵏ | — | `_p5`: 159 / 31.0 | — |  |
| **[`comp_ellint_1f`](comp_ellint_1.md)** | K(k), modulus k | 104ᵏ / 57.1ᵏ | — | `_p0`: 166 / 32.8 | — |  |
| **[`comp_ellint_2`](comp_ellint_2.md)** | E(k), modulus k | 104ᵏ / 68.3ᵏ | — | `_p16`: 170 / 35.6 | — |  |
| **[`comp_ellint_2f`](comp_ellint_2.md)** | E(k), modulus k | 103ᵏ / 56.1ᵏ | — | `_p0`: 177 / 40.2 | — |  |
| **[`comp_ellint_3`](comp_ellint_3_64.md)** | Π(ν, k), modulus k | 586ˢ / 479ˢ | — | `_p0`: 297 / 171 | — |  |
| **[`comp_ellint_3f`](comp_ellint_3.md)** | Π(ν, k), modulus k | 586ˢ / 479ˢ | — | `_p0`: 160 / 54.2 | — |  |
| **[`cosd`](sind.md)** | cos(πx/180) | 120ᵏ / 58.9ᵏ | — | `_p0`: 99.6 / 15.5 | — |  |
| **[`cosdf`](sindf.md)** | cos(πx/180) | 93.0ᵏ / 12.5ᵏ | 88.5 / 10.7 | `_p0`: 87.9 / 10.1 | 111 / 20.3 | [`cosdf_tmd`](../Mathri/Special/Deg/F32/CR/TMD.lean#L352), [`cosdf_in_tmd`](../Mathri/Special/Deg/F32/IN/TMD.lean#L94) |
| **[`cosm1`](cosm1.md)** | cos(x)-1 | 83.1ᵖ / 20.9ᵖ | — | `_p0`: 75.3 / 19.5 | — |  |
| **[`cosm1f`](cosm1.md)** | cos(x)-1 | 58.8ᵖ / 10.2ᵖ | — | `_p0`: 50.1 / 8.0 | — |  |
| **[`cot`](cot.md)** | 1/tan(x) | 67.0ᵖ / 13.4ᵖ | — | `_p0`: 85.8 / 22.2 | — |  |
| **[`cotf`](cotf.md)** | 1/tan(x) | 48.2ᵖ / 7.0ᵖ | 57.6 / 10.1 | `_p0`: 57.6 / 10.1 | 72.5 / 11.3 | [`cotf_cell`](../Mathri/Special/Cot/F32/CR/TMD.lean#L259) |
| **[`coth`](sech.md)** | 1/tanh(x) | — | — | `_p0`: 105 / 24.4 | — |  |
| **[`cothf`](sech.md)** | 1/tanh(x) | — | 87.5 / 16.9 | `_p0`: 87.5 / 16.9 | 103 / 18.6 | [`cothf_cell`](../Mathri/Special/Sech/F32/CR/TMD.lean#L97) |
| **[`cotpi`](cotpi.md)** | 1/tan(πx) | 69.2ᵖ / 13.4ᵖ | — | `_p0`: 50.0 / 12.1 | — |  |
| **[`cotpif`](cotpi.md)** | 1/tan(πx) | 45.0ᵖ / 7.0ᵖ | — | `_p0`: 48.4 / 6.2 | — |  |
| **[`csc`](csc.md)** | 1/sin(x) | 83.8ᵖ / 18.3ᵖ | — | `_p0`: 85.3 / 17.6 | — |  |
| **[`cscf`](cscf.md)** | 1/sin(x) | 56.6ᵖ / 9.1ᵖ | 55.3 / 8.0 | `_p0`: 55.3 / 8.0 | 70.7 / 9.5 | [`cscf_cell`](../Mathri/Special/Csc/F32/CR/TMD.lean#L302) |
| **[`csch`](sech.md)** | 1/sinh(x) | — | — | `_p0`: 104 / 21.8 | — |  |
| **[`cschf`](sech.md)** | 1/sinh(x) | — | 70.8 / 18.1 | `_p0`: 70.8 / 18.1 | 85.7 / 19.9 | [`cschf_cell`](../Mathri/Special/Sech/F32/CR/TMD.lean#L94) |
| **[`dawson`](dawson.md)** | e<sup>-x²</sup>·∫₀ˣ e<sup>t²</sup> dt | 61.5ᵏ / 31.1ᵏ | — | `_p4`: 84.0 / 15.9 | — |  |
| **[`dawsonf`](dawsonf.md)** | e<sup>-x²</sup>·∫₀ˣ e<sup>t²</sup> dt | 59.5ᵏ / 25.3ᵏ | 85.4 / 16.8 | `_p0`: 85.4 / 16.8 | 100 / 19.1 | [`dawsonf_cell`](../Mathri/Special/Dawson/F32/CR/TMD.lean#L74) |
| **[`digamma`](digamma.md)** | Γ′(x)/Γ(x) | 119ᵖ / 46.8ᵖ | — | `_p0` (x < 0: 1 ulp or 2<sup>-53</sup>): 68.2 / 26.0 | — |  |
| **[`digammaf`](digamma.md)** | Γ′(x)/Γ(x) | 83.0ᵖ / 29.4ᵖ | — | `_p0`: 74.3 / 28.6 | — |  |
| **[`dilog`](dilog.md)** | Re Li₂(x) | 341ˢ / 271ˢ | — | `_p0`: 54.7 / 12.7 | — |  |
| **[`dilogf`](dilogf.md)** | Re Li₂(x) | 346ˢ / 273ˢ | — | `_p0`: 224 / 69.6 | — |  |
| **[`ellint_1`](ellint64.md)** | F(k, φ), modulus k | 275ˢ / 223ˢ | — | `_p0`: 414 / 262 | — |  |
| **[`ellint_1f`](ellint_1.md)** | F(k, φ), modulus k | 279ˢ / 222ˢ | — | `_p0`: 114 / 34.1 | — |  |
| **[`ellint_2`](ellint64.md)** | E(k, φ), modulus k | 435ˢ / 360ˢ | — | `_p0`: 467 / 332 | — |  |
| **[`ellint_2f`](ellint_2.md)** | E(k, φ), modulus k | 437ˢ / 361ˢ | — | `_p0`: 152 / 52.6 | — |  |
| **[`ellint_3`](ellint_3.md)** | Π(ν, φ, k), modulus k | 508ˢ / 452ˢ | — | `_p0k`: 517 / 429 | — |  |
| **[`ellint_3f`](ellint_3.md)** | Π(ν, φ, k), modulus k | 512ˢ / 452ˢ | — | `_p0k`: 205 / 141 | — |  |
| **[`entr`](entr.md)** | -x·log(x) | — | — | `_p0`: 211 / 87.3 | — |  |
| **[`entrf`](entrf.md)** | -x·log(x) | — | — | `_p0`: 79.4 / 46.1 | — |  |
| **[`erfcinv`](erfcinv.md)** | the inverse of erfc | 184ᵖ / 81.2ᵖ | — | `_p2`: 149 / 27.1 | — |  |
| **[`erfcinvf`](erfcinv.md)** | the inverse of erfc | 73.0ᵖ / 25.1ᵖ | 161 / 32.3 | `_p0`: 161 / 32.3 | 176 / 35.3 | [`erfcinvf_cell`](../Mathri/Special/Erfcinv/F32/CR/TMD.lean#L78) |
| **[`erfcx`](erfcx.md)** | e<sup>x²</sup>·erfc(x) | 112ˢ / 42.1ˢ | — | `_p3`: 130 / 51.0 | — |  |
| **[`erfcxf`](erfcxf.md)** | e<sup>x²</sup>·erfc(x) | 53.1ᵖ / 21.5ᵖ | 90.3 / 28.3 | `_p0`: 90.3 / 28.3 | 106 / 30.3 | [`erfcxf_cell`](../Mathri/Special/Erfcx/F32/CR/TMD.lean#L112) |
| **[`erfi`](erfi.md)** | 2/√π·∫₀ˣ e<sup>t²</sup> dt | — | — | `_p5`: 86.8 / 22.7 | — |  |
| **[`erfif`](erfif.md)** | 2/√π·∫₀ˣ e<sup>t²</sup> dt | — | 88.4 / 19.5 | `_p0`: 88.4 / 19.5 | 102 / 21.4 | [`erfif_cell`](../Mathri/Special/Erfi/F32/CR/TMD.lean#L165) |
| **[`erfinv`](erfinv.md)** | the inverse of erf | 170ᵖ / 72.5ᵖ | — | `_p2`: 151 / 29.4 | — |  |
| **[`erfinvf`](erfinv.md)** | the inverse of erf | 65.2ᵖ / 19.1ᵖ | 162 / 35.0 | `_p0`: 162 / 35.0 | 178 / 38.4 | [`erfinvf_cell`](../Mathri/Special/Erfinv/F32/CR/TMD.lean#L42) |
| **[`expint`](expint.md)** | Ei(x) | 219ˢ / 88.9ˢ | — | `_p0`: 62.3 / 18.9 | — |  |
| **[`expintf`](expintf.md)** | Ei(x) | 225ˢ / 91.0ˢ | — | `_p0`: 217 / 78.9 | — |  |
| **[`expint_e1`](expint_e1.md)** | E₁(x) | 216ˢ / 89.0ˢ | — | `_p0`: 49.9 / 13.5 | — |  |
| **[`expint_e1f`](expint_e1f.md)** | E₁(x) | 222ˢ / 91.4ˢ | — | `_p0`: 149 / 38.8 | — |  |
| **[`expmx2`](expmx2.md)** | e<sup>-x²</sup> | 216ᵏ / 109ᵏ | — | `_p0`: 75.0 / 13.5 | — |  |
| **[`expmx2f`](expmx2.md)** | e<sup>-x²</sup> | — | 56.0 / 8.0 | `_p0`: 56.0 / 8.0 | 71.0 / 9.5 | [`expmx2f_cell`](../Mathri/Special/Expmx2/F32/CR/TMD.lean#L49) |
| **[`exprel`](exprel.md)** | (e<sup>x</sup>-1)/x | 82.0ˢ / 26.3ˢ | — | `_p3`: 76.0 / 23.1 | — |  |
| **[`exprelf`](exprel.md)** | (e<sup>x</sup>-1)/x | 88.8ˢ / 28.3ˢ | — | `_p0`: 104 / 26.4 | — |  |
| **[`expx2`](expx2.md)** | e<sup>x²</sup> | 216ᵏ / 105ᵏ | — | `_p0`: 72.8 / 12.8 | — |  |
| **[`expx2f`](expx2.md)** | e<sup>x²</sup> | 204ᵏ / 77.2ᵏ | 52.9 / 8.0 | `_p0`: 52.9 / 8.0 | 68.0 / 10.0 | [`expx2f_cell`](../Mathri/Special/Expx2/F32/CR/TMD.lean#L43) |
| **[`fresnel_c`](fresnel.md)** | ∫₀ˣ cos(πt²/2) dt | 50.2ᵏ / 34.0ᵏ | — | `_p0`: 59.5 / 17.4 | — |  |
| **[`fresnel_cf`](fresnelf.md)** | ∫₀ˣ cos(πt²/2) dt | 45.1ᵏ / 21.0ᵏ | — | `_p0`: 88.3 / 27.1 | — |  |
| **[`fresnel_s`](fresnel.md)** | ∫₀ˣ sin(πt²/2) dt | 48.8ᵏ / 34.0ᵏ | — | `_p0`: 60.0 / 17.4 | — |  |
| **[`fresnel_sf`](fresnelf.md)** | ∫₀ˣ sin(πt²/2) dt | 45.0ᵏ / 21.0ᵏ | — | `_p0`: 88.9 / 27.1 | — |  |
| **[`gamma_p`](gammainc.md)** | P(a, x) = γ(a, x)/Γ(a) | 458ᵏ / 446ᵏ | — | `_p3`: 211 / 151 | — |  |
| **[`gamma_p_invf`](gamma_p_inv.md)** | the x with P(a, x) = p | — | — | `_p0` | — |  |
| **[`gamma_pf`](gammainc.md)** | P(a, x) = γ(a, x)/Γ(a) | 252ᵖ / 210ᵖ | — | `_p0`: 182 / 108 | — |  |
| **[`gamma_q`](gammainc.md)** | Q(a, x) = 1 − P(a, x) | 458ᵏ / 446ᵏ | — | `_p3`: 208 / 163 | — |  |
| **[`gamma_q_invf`](gamma_p_inv.md)** | the x with Q(a, x) = q | — | — | `_p0` | — |  |
| **[`gamma_qf`](gammainc.md)** | Q(a, x) = 1 − P(a, x) | 255ᵖ / 210ᵖ | — | `_p0`: 251 / 122 | — |  |
| **[`gd`](gd64.md)** | atan(sinh(x)), the Gudermannian | — | — | `_p0`: 96.0 / 20.0 | — |  |
| **[`gdf`](gd.md)** | atan(sinh(x)), the Gudermannian | — | — | `_p0`: 129 / 54.3 | — |  |
| **[`gelu`](gelu.md)** | x·Φ(x) | — | — | `_p5`: 111 / 37.0 | — |  |
| **[`geluf`](geluf.md)** | x·Φ(x) | — | 90.6 / 17.1 | `_p0`: 90.6 / 17.1 | 109 / 24.0 | [`geluf_cell`](../Mathri/Special/Gelu/F32/CR/TMD.lean#L128) |
| **[`hypot3`](hypot3.md)** | √(x²+y²+z²) | 47.2ˢ / 19.0ˢ | — | `_p0`: 55.3 / 5.9 | — |  |
| **[`hypot3f`](hypot3.md)** | √(x²+y²+z²) | 33.0ᵖ / 6.0ᵖ | 34.1 / 5.0 | `_p0`: 34.1 / 5.0 | 76.5 / 16.5 | — |
| **[`i0`](besselin.md)** | I<sub>0</sub>(x) | 111ᵖ / 36.8ᵖ | — | `_p0`: 58.4 / 14.8 | — |  |
| **[`i0f`](besseli.md)** | I₀(x) | 50.1ᵖ / 16.8ᵖ | 53.0 / 7.0 | `_p0`: 42.8 / 5.0 | 67.6 / 10.6 | [`i0f_cell`](../Mathri/Special/BesselI/F32/CR/TMD.lean#L213) |
| **[`i0e`](besselin.md)** | e<sup>-\|x\|</sup>·I<sub>0</sub>(x) | 121ᵖ / 40.7ˢ | — | `_p0`: 48.2 / 9.1 | — |  |
| **[`i0ef`](besselin.md)** | e<sup>-\|x\|</sup>·I<sub>0</sub>(x) | 62.3ᵖ / 18.7ᵖ | — | `_p0`: 46.4 / 5.6 | — |  |
| **[`i1`](besselin.md)** | I<sub>1</sub>(x) | 103ˢ / 34.1ˢ | — | `_p0`: 65.3 / 16.6 | — |  |
| **[`i1f`](besseli.md)** | I₁(x) | 52.5ᵖ / 8.0ᵖ | 52.6 / 7.0 | `_p0`: 43.0 / 5.0 | 67.9 / 10.7 | [`i1f_cell`](../Mathri/Special/BesselI/F32/CR/TMD.lean#L216) |
| **[`i1e`](besselin.md)** | e<sup>-\|x\|</sup>·I<sub>1</sub>(x) | 128ˢ / 39.3ˢ | — | `_p0`: 52.7 / 10.1 | — |  |
| **[`i1ef`](besselin.md)** | e<sup>-\|x\|</sup>·I<sub>1</sub>(x) | 55.7ᵖ / 11.8ᵖ | — | `_p0`: 47.8 / 5.0 | — |  |
| **[`i2`](besselin.md)** | I<sub>2</sub>(x) | 132ᵖ / 76.1ᵖ | — | `_p0`: 65.1 / 17.2 | — |  |
| **[`i2f`](besselin.md)** | I<sub>2</sub>(x) | 46.5ᵖ / 8.0ᵖ | — | `_p0`: 53.9 / 10.6 | — |  |
| **[`invgd`](invgd64.md)** | asinh(tan(x)), its inverse | — | — | `_p0`: 104 / 33.3 | — |  |
| **[`invgdf`](invgd.md)** | asinh(tan(x)), its inverse | — | — | `_p0`: 169 / 42.6 | — |  |
| **[`ivf`](iv.md)** | I<sub>v</sub>(x), v real | — | — | `_p0k`: 166 / 109 | — |  |
| **[`j0`](besselj.md)** | J<sub>0</sub>(x) | 43.7ᵃ / 12.0ᵐ | — | `_p0`: 47.3 / 8.2 | — |  |
| **[`j0f`](besselj.md)** | J<sub>0</sub>(x) | 30.1ᵏ / 10.0ᵐᵏ | — | `_p0`: 50.7 / 8.3 | — |  |
| **[`j1`](besselj.md)** | J<sub>1</sub>(x) | 39.6ᵃ / 9.0ᵃ | — | `_p0`: 51.6 / 9.6 | — |  |
| **[`j1f`](besselj.md)** | J<sub>1</sub>(x) | 30.0ᵏ / 8.0ᵐ | — | `_p0`: 53.6 / 9.0 | — |  |
| **[`jincpi`](jincpi.md)** | 2·J<sub>1</sub>(πx)/(πx) | 117ᵖ / 47.9ᵖ | — | `_p0`: 64.9 / 13.1 | — |  |
| **[`jincpif`](jincpi.md)** | 2·J<sub>1</sub>(πx)/(πx) | 52.1ᵖ / 14.3ᵖ | — | `_p0`: 71.5 / 11.9 | — |  |
| **[`jn`](jn.md)** | J<sub>n</sub>(x), n an `int` | — | — | `_p0k`: 131 / 53.8 | — |  |
| **[`jnf`](jn.md)** | J<sub>n</sub>(x), n an `int` | — | — | `_p0k`: 46.6 / 20.5 | — |  |
| **[`jvf`](jv.md)** | J<sub>v</sub>(x), v real, \|v\| ≤ 2²⁴ | — | — | `_p0k`: 178 / 131 | — |  |
| **[`k0`](besselk.md)** | K<sub>0</sub>(x) | 154ˢ / 77.4ˢ | — | `_p0`: 62.3 / 18.2 | — |  |
| **[`k0f`](besselk.md)** | K<sub>0</sub>(x) | 62.1ᵖ / 19.8ᵖ | — | `_p0`: 61.5 / 16.9 | — |  |
| **[`k0e`](besselk.md)** | e<sup>x</sup>·K<sub>0</sub>(x) | 142ˢ / 59.5ˢ | — | `_p0`: 56.0 / 13.8 | — |  |
| **[`k0ef`](besselk.md)** | e<sup>x</sup>·K<sub>0</sub>(x) | 58.7ᵖ / 20.6ᵖ | — | `_p0`: 56.5 / 14.6 | — |  |
| **[`k1`](besselk.md)** | K<sub>1</sub>(x) | 161ᵖ / 81.8ˢ | — | `_p0`: 62.0 / 18.1 | — |  |
| **[`k1f`](besselk.md)** | K<sub>1</sub>(x) | 66.0ᵖ / 20.3ᵖ | — | `_p0`: 62.3 / 17.1 | — |  |
| **[`k1e`](besselk.md)** | e<sup>x</sup>·K<sub>1</sub>(x) | 153ˢ / 63.1ˢ | — | `_p0`: 56.5 / 14.1 | — |  |
| **[`k1ef`](besselk.md)** | e<sup>x</sup>·K<sub>1</sub>(x) | 63.9ᵖ / 20.9ᵖ | — | `_p0`: 57.1 / 15.0 | — |  |
| **[`k2`](besselk.md)** | K<sub>2</sub>(x) | 192ᵏ / 143ᵏ | — | `_p0`: 78.8 / 26.1 | — |  |
| **[`k2f`](besselk.md)** | K<sub>2</sub>(x) | 69.6ᵖ / 26.3ᵖ | — | `_p0`: 62.0 / 17.3 | — |  |
| **[`kl_div`](kl_div.md)** | x·log(x/y)-x+y | — | — | `_p0`: 84.1 / 21.4 | — |  |
| **[`kl_divf`](kl_div.md)** | x·log(x/y)-x+y | — | — | `_p0`: 54.0 / 9.5 | — |  |
| **[`kvf`](iv.md)** | K<sub>v</sub>(x), v real | — | — | `_p0k`: 125 / 76.6 | — |  |
| **[`lambertw0`](lambertw0.md)** | W₀(x) | 580ˢ / 405ˢ | — | `_p0`: 86.9 / 25.2 | — |  |
| **[`lambertw0f`](lambertw0f.md)** | W₀(x) | 586ˢ / 407ˢ | — | `_p0`: 166 / 37.1 | — |  |
| **[`lambertwm1`](lambertwm1.md)** | W<sub>-1</sub>(x) | 318ˢ / 197ˢ | — | `_p0`: 93.5 / 27.2 | — |  |
| **[`lambertwm1f`](lambertwm1f.md)** | W<sub>-1</sub>(x) | 326ˢ / 200ˢ | — | `_p0`: 165 / 34.9 | — |  |
| **[`lbeta`](lbeta.md)** | log B(a, b), a, b > 0 | 196ᵖ / 110ᵖ | — | `_p0k`: 97.3 / 56.4 | — |  |
| **[`lbetaf`](lbeta.md)** | log B(a, b), a, b > 0 | 86.1ᵖ / 63.8ᵖ | — | `_p0k`: 103 / 57.2 | — |  |
| **[`log1mexp`](exprel.md)** | log(1-e<sup>x</sup>) | — | — | `_p3`: 155 / 49.6 | — |  |
| **[`log1mexpf`](exprel.md)** | log(1-e<sup>x</sup>) | — | 169 / 53.6 | `_p0`: 168 / 55.4 | 185 / 56.8 | [`log1mexpf_cell`](../Mathri/Special/Exprel/F32/CR/TMD.lean#L152) |
| **[`log1pexp`](logistic.md)** | log(1+e<sup>x</sup>) | 113ˢ / 42.5ˢ | — | `_p2`: 163 / 53.9 | — |  |
| **[`log1pexpf`](logistic.md)** | log(1+e<sup>x</sup>) | 119ˢ / 45.4ˢ | 168 / 54.6 | `_p0`: 168 / 54.6 | 183 / 59.0 | [`log1pexpf_cell`](../Mathri/Special/Logistic/F32/CR/TMD.lean#L168) |
| **[`log1pmx`](log1pmx.md)** | log(1+x)-x | 80.2ᵖ / 19.2ᵖ | — | `_p0`: 69.0 / 18.0 | — |  |
| **[`log1pmxf`](exprel.md)** | log(1+x)-x | 48.2ᵖ / 7.7ᵖ | — | `_p0`: 120 / 38.5 | — |  |
| **[`log_ndtr`](log_ndtr.md)** | log Φ(x) | — | — | `_p5`: 234 / 96.4 | — |  |
| **[`log_ndtrf`](log_ndtrf.md)** | log Φ(x) | — | — | `_p0`: 205 / 69.6 | — |  |
| **[`logaddexp`](logaddexp64.md)** | log(e<sup>x</sup>+e<sup>y</sup>) | — | — | `_p0k`: 141 / 73.7 | — |  |
| **[`logaddexpf`](logaddexpf.md)** | log(e<sup>x</sup>+e<sup>y</sup>) | — | — | `_p0`: 120 / 43.0 | — | [`logaddexpf_zero`](../Mathri/Special/Logaddexp/F32/P0/TMD.lean#L27) (for `_p0`) |
| **[`logcosh`](logcosh64.md)** | log(cosh(x)) | 125ˢ / 32.4ˢ | — | `_p0`: 87.5 / 26.5 | — |  |
| **[`logcoshf`](logcosh.md)** | log(cosh(x)) | 131ˢ / 34.2ˢ | — | `_p0`: 132 / 37.6 | — |  |
| **[`logistic`](logistic.md)** | 1/(1+e<sup>-x</sup>) | 68.8ᵖ / 12.2ᵖ | — | `_p2`: 79.6 / 12.6 | — |  |
| **[`logisticf`](logistic.md)** | 1/(1+e<sup>-x</sup>) | 53.1ᵖ / 6.6ᵖ | 106 / 27.7 | `_p0`: 106 / 27.7 | 120 / 29.3 | [`logisticf_cell`](../Mathri/Special/Logistic/F32/CR/TMD.lean#L165) |
| **[`logit`](logistic.md)** | log(x/(1-x)) | 92.9ᵖ / 36.1ᵖ | — | `_p2`: 132 / 42.5 | — |  |
| **[`logitf`](logistic.md)** | log(x/(1-x)) | 49.9ᵖ / 10.4ᵖ | 140 / 43.6 | `_p0`: 140 / 43.6 | 154 / 45.2 | [`logitf_cell`](../Mathri/Special/Logistic/F32/CR/TMD.lean#L171) |
| **[`ndtr`](ndtr.md)** | Φ(x), the normal distribution function | 67.3ᵏ / 34.0ᵏ | — | `_p5`: 93.3 / 33.5 | — |  |
| **[`ndtrf`](ndtr.md)** | Φ(x), the normal distribution function | 70.2ᵏ / 31.2ᵏ | 93.6 / 29.5 | `_p0`: 93.6 / 29.5 | 109 / 31.6 | [`ndtrf_cell`](../Mathri/Special/Ndtr/F32/CR/TMD.lean#L123) |
| **[`ndtri`](ndtri.md)** | the inverse of Φ | 70.5ˢ / 14.8ˢ | — | `_p3`: 162 / 30.1 | — |  |
| **[`ndtrif`](ndtri.md)** | the inverse of Φ | 77.7ˢ / 16.9ˢ | 169 / 33.9 | `_p0`: 169 / 33.9 | 186 / 37.5 | [`ndtrif_cell`](../Mathri/Special/Ndtri/F32/CR/TMD.lean#L77) |
| **[`npdf`](npdf.md)** | e<sup>-x²/2</sup>/√(2π) | 84.6ˢ / 31.5ˢ | — | `_p0`: 81.9 / 16.4 | — |  |
| **[`npdff`](npdf.md)** | e<sup>-x²/2</sup>/√(2π) | 71.7ˢ / 21.0ˢ | 62.3 / 8.0 | `_p0`: 62.3 / 8.0 | 77.1 / 10.0 | [`npdff_cell`](../Mathri/Special/Npdf/F32/CR/TMD.lean#L47) |
| **[`powm1`](powm1.md)** | x<sup>y</sup>-1 | 120ᵖ / 42.3ᵖ | — | `_p0`: 105 / 34.0 | — |  |
| **[`powm1f`](powm1.md)** | x<sup>y</sup>-1 | 112ᵖ / 18.5ᵖ | — | `_p0`: 72.7 / 11.1 | — |  |
| **[`rcbrt`](rcbrt.md)** | 1/∛x | 76.0ᵖ / 9.4ᵖ | — | `_p0`: 41.6 / 7.0 | — |  |
| **[`rcbrtf`](rcbrt.md)** | 1/∛x | 52.3ᵖ / 7.7ᵖ | — | `_p0`: 43.7 / 6.0 | — |  |
| **[`rel_entr`](rel_entr.md)** | x·log(x/y) | — | — | `_p0`: 78.8 / 17.4 | — |  |
| **[`rel_entrf`](rel_entr.md)** | x·log(x/y) | — | — | `_p0`: 52.1 / 9.5 | — |  |
| **[`rerf`](rerf.md)** | 1/erf(x) | 85.2ᵖ / 26.0ᵖ | — | `_p0`: 64.3 / 9.6 | — |  |
| **[`rerff`](rerf.md)** | 1/erf(x) | 55.1ᵖ / 7.0ᵖ | 47.6 / 6.0 | `_p0`: 47.6 / 6.0 | 66.5 / 8.4 | [`rerff_cell`](../Mathri/Special/Rerf/F32/CR/TMD.lean#L63) |
| **[`rgamma`](rgamma.md)** | 1/Γ(x) | 148ᵏ / 45.1ᵏ | — | `_p2`: 221 / 92.7 | — |  |
| **[`rgammaf`](rgamma.md)** | 1/Γ(x) | 125ᵏ / 37.9ᵏ | — | `_p0`: 225 / 93.7 | — |  |
| **[`riemann_zeta`](riemann_zeta.md)** | ζ(s) | 281ˢ / 153ˢ | — | `_p0`: 70.7 / 22.2 | — |  |
| **[`riemann_zetaf`](riemann_zeta.md)** | ζ(s) | 287ˢ / 156ˢ | — | `_p0`: 50.8 / 8.1 | — |  |
| **[`sec`](sec.md)** | 1/cos(x) | 82.7ᵖ / 18.3ᵖ | — | `_p0`: 86.0 / 18.0 | — |  |
| **[`secf`](secf.md)** | 1/cos(x) | 57.9ᵖ / 9.3ᵖ | 56.3 / 9.0 | `_p0`: 56.3 / 9.0 | 71.3 / 10.0 | [`secf_cell`](../Mathri/Special/Sec/F32/CR/TMD.lean#L286) |
| **[`sech`](sech.md)** | 1/cosh(x) | — | — | `_p0`: 104 / 21.8 | — |  |
| **[`sechf`](sech.md)** | 1/cosh(x) | — | 65.9 / 15.5 | `_p0`: 65.9 / 15.5 | 80.8 / 17.1 | [`sechf_cell`](../Mathri/Special/Sech/F32/CR/TMD.lean#L91) |
| **[`shi`](shi.md)** | Shi(x) | 224ᵏ / 149ˢ | — | `_p0`: 57.4 / 13.6 | — |  |
| **[`shif`](shif.md)** | ∫₀ˣ sinh(t)/t dt | 140ᵏ / 116ᵏ | — | `_p0`: 141 / 20.8 | — |  |
| **[`si`](si.md)** | Si(x) | 82.9ᵏ / 36.9ˢ | — | `_p0`: 54.4 / 13.4 | — |  |
| **[`sif`](si.md)** | Si(x) | 57.3ᵏ / 38.3ˢ | — | `_p0`: 60.7 / 14.2 | — |  |
| **[`silu`](silu.md)** | x/(1+e<sup>-x</sup>) | — | — | `_p3`: 55.8 / 7.5 | — |  |
| **[`siluf`](siluf.md)** | x/(1+e<sup>-x</sup>) | — | 69.0 / 9.2 | `_p0`: 69.0 / 9.2 | 87.0 / 18.1 | [`siluf_cell`](../Mathri/Special/Silu/F32/CR/TMD.lean#L207) |
| **[`sinc`](sinc.md)** | sin(x)/x | 90.6ᵖ / 18.2ᵖ | — | `_p0`: 90.8 / 19.0 | — |  |
| **[`sincf`](sinc.md)** | sin(x)/x | 56.1ᵖ / 9.1ᵖ | — | `_p0`: 50.2 / 8.2 | — |  |
| **[`sincos`](sincos.md)** | sin(x) and cos(x) at once | 63.2ᵖ / 21.1ᶜᵖ | — | `_p0`: 38.5 / 9.9 | — |  |
| **[`sincosf`](sincos.md)** | sin(x) and cos(x) at once | 41.5ᵃ / 10.7ᵖ | — | `_p0`: 34.8 / 8.8 | — |  |
| **[`sincospi`](sincospi.md)** | sin(πx) and cos(πx) at once | 50.1ᵃ / 14.9ᵖ | — | `_p0`: 39.8 / 9.2 | — |  |
| **[`sincospif`](sincospi.md)** | sin(πx) and cos(πx) at once | 41.5ᵖ / 7.2ᵖ | — | `_p0`: 31.9 / 9.7 | — |  |
| **[`sincpi`](sincpi.md)** | sin(πx)/(πx) | 63.4ᵖ / 14.3ᵖ | — | `_p0`: 123 / 32.4 | — |  |
| **[`sincpif`](sincpi.md)** | sin(πx)/(πx) | 51.7ᵖ / 7.0ᵖ | 132 / 34.6 | `_p0`: 102 / 21.2 | 152 / 38.6 | [`sincpif_tmd`](../Mathri/Special/Sincpi/F32/CR/TMD.lean#L95), [`sincpif_in_tmd`](../Mathri/Special/Sincpi/F32/CR/TMD.lean#L99) |
| **[`sind`](sind.md)** | sin(πx/180) | 120ᵏ / 59.2ᵏ | — | `_p0`: 98.5 / 15.8 | — |  |
| **[`sindf`](sindf.md)** | sin(πx/180) | 89.3ᵏ / 28.8ᵏ | 90.3 / 11.0 | `_p0`: 90.3 / 10.6 | 114 / 21.1 | [`sindf_tmd`](../Mathri/Special/Deg/F32/CR/TMD.lean#L349), [`sindf_in_tmd`](../Mathri/Special/Deg/F32/IN/TMD.lean#L91) |
| **[`sinhc`](sinhc.md)** | sinh(x)/x | — | — | `_p0`: 100 / 25.7 | — |  |
| **[`sinhcf`](sinhc.md)** | sinh(x)/x | — | 111 / 28.5 | `_p0`: 68.1 / 11.1 | 128 / 32.9 | [`sinhcf_tmd`](../Mathri/Special/Sinhc/F32/CR/TMD.lean#L39), [`sinhcf_in_tmd`](../Mathri/Special/Sinhc/F32/CR/TMD.lean#L43) |
| **[`sinmx`](sinmx.md)** | sin(x)-x | 78.5ᵖ / 21.1ᵖ | — | `_p0`: 34.1 / 6.1 | — |  |
| **[`sinmxf`](sinmx.md)** | sin(x)-x | 49.7ᵖ / 8.9ᵖ | — | `_p0`: 37.9 / 5.2 | — |  |
| **[`softmax2`](softmax2.md)** | e<sup>x</sup>/(e<sup>x</sup>+e<sup>y</sup>) | — | — | `_p0`: 158 / 67.9 | — |  |
| **[`softmax2f`](softmax2f.md)** | e<sup>x</sup>/(e<sup>x</sup>+e<sup>y</sup>) | — | — | `_p0`: 58.3 / 7.4 | — |  |
| **[`sqrt1pm1`](exprel.md)** | √(1+x)-1 | 47.3ᵖ / 9.3ᵖ | — | `_p2`: 44.0 / 15.7 | — |  |
| **[`sqrt1pm1f`](exprel.md)** | √(1+x)-1 | 30.2ᵖ / 6.3ᵖ | — | `_p0`: 49.6 / 15.1 | — |  |
| **[`tand`](sind.md)** | tan(πx/180) | 128ᵏ / 60.8ᵏ | — | `_p0`: 134 / 43.3 | — |  |
| **[`tandf`](sindf.md)** | tan(πx/180) | 92.0ᵏ / 27.1ᵏ | 101 / 14.1 | `_p0`: 101 / 13.9 | 125 / 23.0 | [`tandf_tmd`](../Mathri/Special/Deg/F32/CR/TMD.lean#L355), [`tandf_in_tmd`](../Mathri/Special/Deg/F32/IN/TMD.lean#L97) |
| **[`trigamma`](trigamma.md)** | the derivative of digamma | 122ˢ / 32.1ˢ | — | `_p0`: 56.7 / 19.9 | — |  |
| **[`trigammaf`](trigammaf.md)** | the derivative of digamma | 59.5ᵖ / 18.9ᵖ | — | `_p0`: 68.2 / 16.0 | — |  |
| **[`xlog1py`](xlog1py.md)** | x·log(1+y) | — | — | `_p0`: 118 / 97.3 | — |  |
| **[`xlog1pyf`](xlog1pyf.md)** | x·log(1+y) | — | — | `_p0`: 69.3 / 68.1 | — |  |
| **[`xlogy`](xlogy.md)** | x·log(y) | — | — | `_p0`: 118 / 96.8 | — |  |
| **[`xlogyf`](xlogyf.md)** | x·log(y) | — | — | `_p0`: 58.9 / 56.1 | — |  |
| **[`y0`](besselj.md)** | Y<sub>0</sub>(x) | 62.1ᵐ / 30.9ᵐ | — | `_p0`: 74.7 / 19.1 | — |  |
| **[`y0f`](besselj.md)** | Y<sub>0</sub>(x) | 51.7ᵖ / 16.2ᵖ | — | `_p0`: 56.2 / 16.4 | — |  |
| **[`y1`](besselj.md)** | Y<sub>1</sub>(x) | 65.5ᵐ / 27.0ᵐ | — | `_p0`: 72.5 / 19.1 | — |  |
| **[`y1f`](besselj.md)** | Y<sub>1</sub>(x) | 53.3ᵖ / 15.9ᵖ | — | `_p0`: 56.4 / 16.4 | — |  |
| **[`yn`](jn.md)** | Y<sub>n</sub>(x), n an `int` | — | — | `_p0k`: 149 / 77.7 | — |  |
| **[`ynf`](jn.md)** | Y<sub>n</sub>(x), n an `int` | — | — | `_p0k`: 60.7 / 29.2 | — |  |
| **[`yvf`](jv.md)** | Y<sub>v</sub>(x), v real, \|v\| ≤ 2²⁴ | — | — | `_p0k`: 213 / 159 | — |  |
| **[`zeta`](zeta.md)** | Σ(n+q)<sup>-s</sup> from n = 0, the Hurwitz ζ(s, q), s > 1 and q > 0 | 339ˢ / 335ˢ | — | `_p0`: 141 / 134 | — |  |
| **[`zetaf`](zeta.md)** | Σ(n+q)<sup>-s</sup> from n = 0, the Hurwitz ζ(s, q), s > 1 and q > 0 | 342ˢ / 337ˢ | — | `_p0`: 82.3 / 67.7 | — |  |
