# Special functions

`mathri_special.h` declares these functions beyond the elementary ones beside the others, with the same suffixes and promises (see the [README](../README.md#functions)).

Most of these functions are not in ISO C. The timings are as in the README, latency / throughput in core cycles of an Apple M4 on typical inputs ([timings.md](timings.md)), and **Best libm** is the better of its two libraries that have special functions, GSL (ˢ; for the binary32 functions too, its binary64 one rounded) and Cephes (ᵏ). More timings are on each function's page. The column `_pN` has the most accurate one; `Φ` is the distribution function of the standard normal law. Their axioms are not from CORE-MATH but state the outcome of our own searches through every binary32 input of a range, with MPFR (for `erfinvf`, `erfcinvf` and `ndtrif`, where the proved binary64 program leaves a doubt); the function's page describes the search, and `MathriTMD` does not prove them. `acotf` rests on those of `atan2f`. `logaddexpf` rests on an axiom of another kind, on how near 0 its result can come.

| Function | | Best libm | `_cr` | `_pN` from | `_in` | Assumptions |
|----------|-|-----------|-------|------------|-------|-------------|
| **[`acosdf`](asindf.md)** | acos(x)·180/π | — | — | `_p0`: 154 / 38.7 | — |  |
| **[`acot`](acot.md)** | atan(1/x) | — | — | `_p0`: 123 / 26.2 | — |  |
| **[`acotf`](acot.md)** | atan(1/x) | — | 103 / 19.5 | `_p0`: 103 / 19.5 | 116 / 23.8 | [`atan2f_tmd`](../Mathri/Atan2/F32/CR/TMD.lean#L40), [`atan2f_in_tmd`](../Mathri/Atan2/F32/IN/TMD.lean#L40) |
| **[`acoth`](acoth.md)** | atanh(1/x) | — | — | `_p0`: 109 / 29.5 | — |  |
| **[`acothf`](acoth.md)** | atanh(1/x) | — | — | `_p0`: 128 / 37.6 | — |  |
| **[`acsc`](acsc.md)** | asin(1/x) | — | — | `_p0`: 142 / 42.5 | — |  |
| **[`acscf`](acsc.md)** | asin(1/x) | — | — | `_p0`: 149 / 29.9 | — |  |
| **[`acsch`](acsch.md)** | asinh(1/x) | — | — | `_p0`: 114 / 38.8 | — |  |
| **[`acschf`](acsch.md)** | asinh(1/x) | — | — | `_p0`: 111 / 28.6 | — |  |
| **[`agm`](agm.md)** | the arithmetic–geometric mean of x and y | — | — | `_p6`: 241 / 73.5 | — |  |
| **[`agmf`](agm.md)** | the arithmetic–geometric mean of x and y | — | — | `_p0`: 172 / 35.1 | — |  |
| **[`asec`](asec.md)** | acos(1/x) | — | — | `_p0`: 142 / 50.0 | — |  |
| **[`asecf`](asec.md)** | acos(1/x) | — | 148 / 53.7 | `_p0`: 148 / 53.7 | 163 / 55.5 | [`asecf_cell`](../Mathri/Special/Asec/F32/CR/TMD.lean#L66) |
| **[`asech`](asech.md)** | acosh(1/x) | — | — | `_p0`: 118 / 43.1 | — |  |
| **[`asechf`](asech.md)** | acosh(1/x) | — | — | `_p0`: 129 / 32.9 | — |  |
| **[`asindf`](asindf.md)** | asin(x)·180/π | — | — | `_p0`: 154 / 32.2 | — |  |
| **[`atandf`](asindf.md)** | atan(x)·180/π | — | — | `_p0`: 100 / 20.5 | — |  |
| **[`betaf`](beta.md)** | Γ(a)Γ(b)/Γ(a+b) | 112ᵏ / 68.3ᵖ | — | `_p0`: 335 / 247 | — |  |
| **[`comp_ellint_1`](comp_ellint_1.md)** | K(k), modulus k | 104ᵏ / 68.0ᵏ | — | `_p5`: 160 / 31.0 | — |  |
| **[`comp_ellint_1f`](comp_ellint_1.md)** | K(k), modulus k | 104ᵏ / 57.1ᵏ | — | `_p0`: 166 / 33.0 | — |  |
| **[`comp_ellint_2`](comp_ellint_2.md)** | E(k), modulus k | 104ᵏ / 68.3ᵏ | — | `_p16`: 171 / 35.6 | — |  |
| **[`comp_ellint_2f`](comp_ellint_2.md)** | E(k), modulus k | 103ᵏ / 56.1ᵏ | — | `_p0`: 178 / 40.6 | — |  |
| **[`cosd`](sind.md)** | cos(πx/180) | 120ᵏ / 58.9ᵏ | — | `_p0`: 98.5 / 15.6 | — |  |
| **[`cosdf`](sindf.md)** | cos(πx/180) | 93.0ᵏ / 12.5ᵏ | 88.2 / 10.6 | `_p0`: 88.3 / 10.3 | 111 / 20.4 | [`cosdf_tmd`](../Mathri/Special/Deg/F32/CR/TMD.lean#L352), [`cosdf_in_tmd`](../Mathri/Special/Deg/F32/IN/TMD.lean#L94) |
| **[`cosm1`](cosm1.md)** | cos(x)-1 | 83.1ᵖ / 20.9ᵖ | — | `_p0`: 74.5 / 19.5 | — |  |
| **[`cosm1f`](cosm1.md)** | cos(x)-1 | 58.8ᵖ / 10.2ᵖ | — | `_p0`: 50.5 / 8.0 | — |  |
| **[`cot`](cot.md)** | 1/tan(x) | 67.0ᵖ / 13.4ᵖ | — | `_p0`: 85.5 / 21.8 | — |  |
| **[`cotf`](cotf.md)** | 1/tan(x) | 48.2ᵖ / 7.0ᵖ | 58.0 / 9.8 | `_p0`: 58.0 / 9.8 | 72.6 / 11.2 | [`cotf_cell`](../Mathri/Special/Cot/F32/CR/TMD.lean#L259) |
| **[`coth`](sech.md)** | 1/tanh(x) | — | — | `_p0`: 105 / 24.4 | — |  |
| **[`cothf`](sech.md)** | 1/tanh(x) | — | 87.6 / 16.9 | `_p0`: 87.6 / 16.9 | 102 / 18.6 | [`cothf_cell`](../Mathri/Special/Sech/F32/CR/TMD.lean#L97) |
| **[`csc`](csc.md)** | 1/sin(x) | 83.8ᵖ / 18.3ᵖ | — | `_p0`: 84.5 / 17.7 | — |  |
| **[`cscf`](cscf.md)** | 1/sin(x) | 56.6ᵖ / 9.1ᵖ | 55.3 / 8.2 | `_p0`: 55.3 / 8.2 | 70.3 / 9.4 | [`cscf_cell`](../Mathri/Special/Csc/F32/CR/TMD.lean#L302) |
| **[`csch`](sech.md)** | 1/sinh(x) | — | — | `_p0`: 104 / 21.7 | — |  |
| **[`cschf`](sech.md)** | 1/sinh(x) | — | 70.5 / 18.1 | `_p0`: 70.5 / 18.1 | 85.3 / 19.8 | [`cschf_cell`](../Mathri/Special/Sech/F32/CR/TMD.lean#L94) |
| **[`dawson`](dawson.md)** | e<sup>-x²</sup>·∫₀ˣ e<sup>t²</sup> dt | 61.5ᵏ / 31.1ᵏ | — | `_p4`: 84.7 / 16.0 | — |  |
| **[`dawsonf`](dawsonf.md)** | e<sup>-x²</sup>·∫₀ˣ e<sup>t²</sup> dt | 59.5ᵏ / 25.3ᵏ | 86.0 / 17.1 | `_p0`: 86.0 / 17.1 | 100 / 19.2 | [`dawsonf_cell`](../Mathri/Special/Dawson/F32/CR/TMD.lean#L74) |
| **[`dilogf`](dilogf.md)** | Re Li₂(x) | 346ˢ / 273ˢ | — | `_p0`: 225 / 69.8 | — |  |
| **[`entr`](entr.md)** | -x·log(x) | — | — | `_p0`: 209 / 87.5 | — |  |
| **[`entrf`](entrf.md)** | -x·log(x) | — | — | `_p0`: 79.0 / 45.5 | — |  |
| **[`erfcinv`](erfcinv.md)** | the inverse of erfc | 184ᵖ / 81.2ᵖ | — | `_p2`: 154 / 30.7 | — |  |
| **[`erfcinvf`](erfcinv.md)** | the inverse of erfc | 73.0ᵖ / 25.1ᵖ | 160 / 34.1 | `_p0`: 160 / 34.1 | 175 / 37.6 | [`erfcinvf_cell`](../Mathri/Special/Erfcinv/F32/CR/TMD.lean#L78) |
| **[`erfcx`](erfcx.md)** | e<sup>x²</sup>·erfc(x) | 112ˢ / 42.1ˢ | — | `_p3`: 131 / 51.7 | — |  |
| **[`erfcxf`](erfcxf.md)** | e<sup>x²</sup>·erfc(x) | 53.1ᵖ / 21.5ᵖ | 90.3 / 28.9 | `_p0`: 90.3 / 28.9 | 104 / 31.0 | [`erfcxf_cell`](../Mathri/Special/Erfcx/F32/CR/TMD.lean#L112) |
| **[`erfi`](erfi.md)** | 2/√π·∫₀ˣ e<sup>t²</sup> dt | — | — | `_p5`: 86.8 / 22.8 | — |  |
| **[`erfif`](erfif.md)** | 2/√π·∫₀ˣ e<sup>t²</sup> dt | — | 88.8 / 19.6 | `_p0`: 88.8 / 19.6 | 102 / 21.6 | [`erfif_cell`](../Mathri/Special/Erfi/F32/CR/TMD.lean#L165) |
| **[`erfinv`](erfinv.md)** | the inverse of erf | 170ᵖ / 72.5ᵖ | — | `_p2`: 155 / 33.1 | — |  |
| **[`erfinvf`](erfinv.md)** | the inverse of erf | 65.2ᵖ / 19.1ᵖ | 163 / 37.1 | `_p0`: 163 / 37.1 | 178 / 40.6 | [`erfinvf_cell`](../Mathri/Special/Erfinv/F32/CR/TMD.lean#L42) |
| **[`expintf`](expintf.md)** | Ei(x) | 225ˢ / 91.0ˢ | — | `_p0`: 217 / 78.9 | — |  |
| **[`expint_e1f`](expint_e1f.md)** | E₁(x) | 222ˢ / 91.4ˢ | — | `_p0`: 149 / 38.5 | — |  |
| **[`expmx2`](expmx2.md)** | e<sup>-x²</sup> | 216ᵏ / 109ᵏ | — | `_p0`: 75.5 / 13.4 | — |  |
| **[`expmx2f`](expmx2.md)** | e<sup>-x²</sup> | — | 55.9 / 7.3 | `_p0`: 55.9 / 7.3 | 71.1 / 9.4 | [`expmx2f_cell`](../Mathri/Special/Expmx2/F32/CR/TMD.lean#L49) |
| **[`exprel`](exprel.md)** | (e<sup>x</sup>-1)/x | 82.0ˢ / 26.3ˢ | — | `_p3`: 76.4 / 23.3 | — |  |
| **[`exprelf`](exprel.md)** | (e<sup>x</sup>-1)/x | 88.8ˢ / 28.3ˢ | — | `_p0`: 104 / 26.8 | — |  |
| **[`expx2`](expx2.md)** | e<sup>x²</sup> | 216ᵏ / 105ᵏ | — | `_p0`: 72.8 / 12.7 | — |  |
| **[`expx2f`](expx2.md)** | e<sup>x²</sup> | 204ᵏ / 77.2ᵏ | 53.0 / 7.1 | `_p0`: 53.0 / 7.1 | 68.0 / 10.0 | [`expx2f_cell`](../Mathri/Special/Expx2/F32/CR/TMD.lean#L43) |
| **[`fresnel_cf`](fresnelf.md)** | ∫₀ˣ cos(πt²/2) dt | 45.1ᵏ / 21.0ᵏ | — | `_p0`: 88.6 / 27.4 | — |  |
| **[`fresnel_sf`](fresnelf.md)** | ∫₀ˣ sin(πt²/2) dt | 45.0ᵏ / 21.0ᵏ | — | `_p0`: 89.0 / 27.4 | — |  |
| **[`gdf`](gd.md)** | atan(sinh(x)), the Gudermannian | — | — | `_p0`: 129 / 54.8 | — |  |
| **[`gelu`](gelu.md)** | x·Φ(x) | — | — | `_p5`: 111 / 37.5 | — |  |
| **[`geluf`](geluf.md)** | x·Φ(x) | — | 90.3 / 17.0 | `_p0`: 90.3 / 17.0 | 121 / 73.5 | [`geluf_cell`](../Mathri/Special/Gelu/F32/CR/TMD.lean#L128) |
| **[`i0f`](besseli.md)** | I₀(x) | 50.1ᵖ / 16.8ᵖ | 52.9 / 7.0 | `_p0`: 42.6 / 5.0 | 67.7 / 10.6 | [`i0f_cell`](../Mathri/Special/BesselI/F32/CR/TMD.lean#L213) |
| **[`i1f`](besseli.md)** | I₁(x) | 52.5ᵖ / 8.0ᵖ | 52.6 / 7.0 | `_p0`: 43.3 / 5.0 | 67.8 / 10.8 | [`i1f_cell`](../Mathri/Special/BesselI/F32/CR/TMD.lean#L216) |
| **[`invgdf`](invgd.md)** | asinh(tan(x)), its inverse | — | — | `_p0`: 169 / 43.0 | — |  |
| **[`lambertw0f`](lambertw0f.md)** | W₀(x) | 586ˢ / 407ˢ | — | `_p0`: 164 / 39.8 | — |  |
| **[`lambertwm1f`](lambertwm1f.md)** | W<sub>-1</sub>(x) | 326ˢ / 200ˢ | — | `_p0`: 165 / 37.3 | — |  |
| **[`log1mexp`](exprel.md)** | log(1-e<sup>x</sup>) | — | — | `_p3`: 155 / 49.9 | — |  |
| **[`log1mexpf`](exprel.md)** | log(1-e<sup>x</sup>) | — | 167 / 53.9 | `_p0`: 168 / 55.5 | 183 / 57.5 | [`log1mexpf_cell`](../Mathri/Special/Exprel/F32/CR/TMD.lean#L152) |
| **[`log1pexp`](logistic.md)** | log(1+e<sup>x</sup>) | 113ˢ / 42.5ˢ | — | `_p2`: 162 / 53.6 | — |  |
| **[`log1pexpf`](logistic.md)** | log(1+e<sup>x</sup>) | 119ˢ / 45.4ˢ | 168 / 54.6 | `_p0`: 168 / 54.6 | 183 / 58.4 | [`log1pexpf_cell`](../Mathri/Special/Logistic/F32/CR/TMD.lean#L168) |
| **[`log1pmxf`](exprel.md)** | log(1+x)-x | 48.2ᵖ / 7.7ᵖ | — | `_p0`: 120 / 38.9 | — |  |
| **[`log_ndtr`](log_ndtr.md)** | log Φ(x) | — | — | `_p5`: 233 / 96.7 | — |  |
| **[`log_ndtrf`](log_ndtrf.md)** | log Φ(x) | — | — | `_p0`: 204 / 70.7 | — |  |
| **[`logaddexpf`](logaddexpf.md)** | log(e<sup>x</sup>+e<sup>y</sup>) | — | — | `_p0`: 120 / 43.1 | — | [`logaddexpf_zero`](../Mathri/Special/Logaddexp/F32/P0/TMD.lean#L27) (for `_p0`) |
| **[`logcoshf`](logcosh.md)** | log(cosh(x)) | 131ˢ / 34.2ˢ | — | `_p0`: 132 / 37.5 | — |  |
| **[`logistic`](logistic.md)** | 1/(1+e<sup>-x</sup>) | 68.8ᵖ / 12.2ᵖ | — | `_p2`: 79.6 / 12.7 | — |  |
| **[`logisticf`](logistic.md)** | 1/(1+e<sup>-x</sup>) | 53.1ᵖ / 6.6ᵖ | 105 / 27.1 | `_p0`: 105 / 27.1 | 121 / 29.1 | [`logisticf_cell`](../Mathri/Special/Logistic/F32/CR/TMD.lean#L165) |
| **[`logit`](logistic.md)** | log(x/(1-x)) | 92.9ᵖ / 36.1ᵖ | — | `_p2`: 129 / 42.4 | — |  |
| **[`logitf`](logistic.md)** | log(x/(1-x)) | 49.9ᵖ / 10.4ᵖ | 139 / 43.7 | `_p0`: 139 / 43.7 | 153 / 45.6 | [`logitf_cell`](../Mathri/Special/Logistic/F32/CR/TMD.lean#L171) |
| **[`ndtr`](ndtr.md)** | Φ(x), the normal distribution function | 67.3ᵏ / 34.0ᵏ | — | `_p5`: 93.4 / 33.7 | — |  |
| **[`ndtrf`](ndtr.md)** | Φ(x), the normal distribution function | 70.2ᵏ / 31.2ᵏ | 93.6 / 29.8 | `_p0`: 93.6 / 29.8 | 109 / 32.0 | [`ndtrf_cell`](../Mathri/Special/Ndtr/F32/CR/TMD.lean#L123) |
| **[`ndtri`](ndtri.md)** | the inverse of Φ | 70.5ˢ / 14.8ˢ | — | `_p3`: 160 / 31.9 | — |  |
| **[`ndtrif`](ndtri.md)** | the inverse of Φ | 77.7ˢ / 16.9ˢ | 167 / 35.7 | `_p0`: 167 / 35.7 | 183 / 39.3 | [`ndtrif_cell`](../Mathri/Special/Ndtri/F32/CR/TMD.lean#L77) |
| **[`npdf`](npdf.md)** | e<sup>-x²/2</sup>/√(2π) | 84.6ˢ / 31.5ˢ | — | `_p0`: 81.3 / 16.4 | — |  |
| **[`npdff`](npdf.md)** | e<sup>-x²/2</sup>/√(2π) | 71.7ˢ / 21.0ˢ | 62.2 / 8.1 | `_p0`: 62.2 / 8.1 | 77.2 / 10.0 | [`npdff_cell`](../Mathri/Special/Npdf/F32/CR/TMD.lean#L47) |
| **[`rgamma`](rgamma.md)** | 1/Γ(x) | 148ᵏ / 45.1ᵏ | — | `_p2`: 225 / 93.1 | — |  |
| **[`rgammaf`](rgamma.md)** | 1/Γ(x) | 125ᵏ / 37.9ᵏ | — | `_p0`: 230 / 94.4 | — |  |
| **[`sec`](sec.md)** | 1/cos(x) | 82.7ᵖ / 18.3ᵖ | — | `_p0`: 85.9 / 18.0 | — |  |
| **[`secf`](secf.md)** | 1/cos(x) | 57.9ᵖ / 9.3ᵖ | 56.6 / 9.0 | `_p0`: 56.6 / 9.0 | 71.3 / 9.6 | [`secf_cell`](../Mathri/Special/Sec/F32/CR/TMD.lean#L286) |
| **[`sech`](sech.md)** | 1/cosh(x) | — | — | `_p0`: 103 / 21.8 | — |  |
| **[`sechf`](sech.md)** | 1/cosh(x) | — | 66.2 / 15.7 | `_p0`: 66.2 / 15.7 | 81.0 / 17.2 | [`sechf_cell`](../Mathri/Special/Sech/F32/CR/TMD.lean#L91) |
| **[`shif`](shif.md)** | ∫₀ˣ sinh(t)/t dt | 140ᵏ / 116ᵏ | — | `_p0`: 142 / 20.8 | — |  |
| **[`silu`](silu.md)** | x/(1+e<sup>-x</sup>) | — | — | `_p3`: 55.6 / 7.5 | — |  |
| **[`siluf`](siluf.md)** | x/(1+e<sup>-x</sup>) | — | 68.4 / 9.2 | `_p0`: 68.4 / 9.2 | 101 / 57.7 | [`siluf_cell`](../Mathri/Special/Silu/F32/CR/TMD.lean#L207) |
| **[`sinc`](sinc.md)** | sin(x)/x | 90.6ᵖ / 18.2ᵖ | — | `_p0`: 90.7 / 18.9 | — |  |
| **[`sincf`](sinc.md)** | sin(x)/x | 56.1ᵖ / 9.1ᵖ | — | `_p0`: 50.4 / 8.4 | — |  |
| **[`sincpi`](sincpi.md)** | sin(πx)/(πx) | 63.4ᵖ / 14.3ᵖ | — | `_p0`: 123 / 32.3 | — |  |
| **[`sincpif`](sincpi.md)** | sin(πx)/(πx) | 51.7ᵖ / 7.0ᵖ | 133 / 34.5 | `_p0`: 101 / 21.3 | 152 / 39.3 | [`sincpif_tmd`](../Mathri/Special/Sincpi/F32/CR/TMD.lean#L45), [`sincpif_in_tmd`](../Mathri/Special/Sincpi/F32/CR/TMD.lean#L49) |
| **[`sind`](sind.md)** | sin(πx/180) | 120ᵏ / 59.2ᵏ | — | `_p0`: 99.9 / 16.0 | — |  |
| **[`sindf`](sindf.md)** | sin(πx/180) | 89.3ᵏ / 28.8ᵏ | 89.3 / 10.7 | `_p0`: 90.5 / 10.5 | 114 / 21.1 | [`sindf_tmd`](../Mathri/Special/Deg/F32/CR/TMD.lean#L349), [`sindf_in_tmd`](../Mathri/Special/Deg/F32/IN/TMD.lean#L91) |
| **[`sinhc`](sinhc.md)** | sinh(x)/x | — | — | `_p0`: 101 / 25.7 | — |  |
| **[`sinhcf`](sinhc.md)** | sinh(x)/x | — | 111 / 28.5 | `_p0`: 68.1 / 11.1 | 128 / 32.8 | [`sinhcf_tmd`](../Mathri/Special/Sinhc/F32/CR/TMD.lean#L39), [`sinhcf_in_tmd`](../Mathri/Special/Sinhc/F32/CR/TMD.lean#L43) |
| **[`softmax2`](softmax2.md)** | e<sup>x</sup>/(e<sup>x</sup>+e<sup>y</sup>) | — | — | `_p0`: 160 / 69.1 | — |  |
| **[`softmax2f`](softmax2f.md)** | e<sup>x</sup>/(e<sup>x</sup>+e<sup>y</sup>) | — | — | `_p0`: 58.3 / 7.4 | — |  |
| **[`sqrt1pm1`](exprel.md)** | √(1+x)-1 | 47.3ᵖ / 9.3ᵖ | — | `_p2`: 44.1 / 15.3 | — |  |
| **[`sqrt1pm1f`](exprel.md)** | √(1+x)-1 | 30.2ᵖ / 6.3ᵖ | — | `_p0`: 49.5 / 15.2 | — |  |
| **[`tand`](sind.md)** | tan(πx/180) | 128ᵏ / 60.8ᵏ | — | `_p0`: 134 / 43.2 | — |  |
| **[`tandf`](sindf.md)** | tan(πx/180) | 92.0ᵏ / 27.1ᵏ | 101 / 14.2 | `_p0`: 101 / 14.2 | 126 / 23.5 | [`tandf_tmd`](../Mathri/Special/Deg/F32/CR/TMD.lean#L355), [`tandf_in_tmd`](../Mathri/Special/Deg/F32/IN/TMD.lean#L97) |
| **[`trigammaf`](trigammaf.md)** | the derivative of digamma | 59.5ᵖ / 18.9ᵖ | — | `_p0`: 68.4 / 15.7 | — |  |
| **[`xlog1py`](xlog1py.md)** | x·log(1+y) | — | — | `_p0`: 119 / 97.9 | — |  |
| **[`xlog1pyf`](xlog1pyf.md)** | x·log(1+y) | — | — | `_p0`: 71.2 / 70.5 | — |  |
| **[`xlogy`](xlogy.md)** | x·log(y) | — | — | `_p0`: 117 / 97.2 | — |  |
| **[`xlogyf`](xlogyf.md)** | x·log(y) | — | — | `_p0`: 59.3 / 55.9 | — |  |
