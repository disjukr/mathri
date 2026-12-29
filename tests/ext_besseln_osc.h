/* Aimed inputs for J_n and Y_n (osc_point, trn_point). In the oscillating region, x > n, r = sqrt(x^2 - n^2) >= 8, g = n^2/r^3 <= 0.1. An error d of the
 * phase shows as d*(1/r + g)/2 of the amplitude where x*f'(x) = 0, and as d where f = 0, and an error of a term of the phase grows
 * with n: so n is log-uniform up to 2^32, and of 64 tries at orders near each other the one closest to a zero of x*f'(x) or of f is taken, near
 *   g = 0.1 (the first floats of the region), g = 0.03, g in between, and r = n/sqrt(3), where the program changes the form of the phase. */
#ifndef EXT_BESSELN_OSC_H
#define EXT_BESSELN_OSC_H
#include <math.h>
#include <stdint.h>

/* phase of J_n: r - n*atan(r/n) - pi/4 */
static long double osc_phase(long double n, long double r) {
  long double t = r / n, w = t * t, p = 0;
  if (t > 0.1L) return r - n * atanl(t) - 0.785398163397448309615660845819875721L;
  for (int i = 12; i >= 1; i--) p = p * w + ((i & 1) ? 1.0L : -1.0L) / (2 * i + 1);
  return n * t * w * p - 0.785398163397448309615660845819875721L;
}

/* rnd gives 64 random bits; where: 0 .. 3 as above; zero: 0 of x*f', 1 of f; Y: 0 for J_n, 1 for Y_n. 0 if there is no such input. */
static int osc_point(uint64_t (*rnd)(void), int where, int zero, int Y, uint32_t *n, float *x) {
  long double best = 9;
  double e = 1 + 31 * ((rnd() >> 11) * 0x1p-53);
  for (int k = 0; k < 64; k++) {
    double c = (rnd() >> 11) * 0x1p-53, m = floor(exp2(e) * (0.75 + 0.5 * ((rnd() >> 11) * 0x1p-53))), r;
    if (m < 2) m = 2;
    if (m > 4294967295.0) m = 4294967295.0;
    double g = where == 0 ? 0.1 : where == 1 ? 0.03 : 0.1 * pow(0.3, c);
    r = where == 3 ? m * 0x1.279a74590331cp-1 : cbrt(m * m / g);
    if (r < 8) r = 8 + c;
    float v = (float)sqrt(r * r + m * m);
    int steps = (int)(rnd() & 7) - (where == 0 ? 0 : 4);
    for (; steps > 0; steps--) v = nextafterf(v, INFINITY);
    for (; steps < 0; steps++) v = nextafterf(v, 0);
    double s = ((double)v - m) * ((double)v + m);
    if (!(s >= 64 && s * s * s >= 100 * (m * m * m * m))) continue;
    long double R = sqrtl((long double)s), G = (long double)m * m / (R * R * R), t = osc_phase(m, R);
    if (Y) t -= 1.57079632679489661923132169163975144L;
    /* f ~ cos t, x*f' ~ -(1 + g*r)/2*cos t - r*sin t */
    long double q = zero ? cosl(t) : sinl(t) + (1 / R + G) / 2 * cosl(t);
    if (fabsl(q) < best) { best = fabsl(q); *n = (uint32_t)m; *x = v; }
  }
  return best < 9;
}

/* The transition region, n >= 16, S = (x^2 - n^2)/n^(4/3) between the tests -S^3 >= 16 and S^3 >= 100, n log-uniform up to 2^32.
 * where: 0 the cut to the oscillating region, 1 the cut to the exponential one, 2 a border of the 8 cells of S (J_n has every other one),
 *   3 a zero of f, 4 of x*f' (the closest of 64 tries), 5 anywhere. 0 if there is no such input. */
static int trn_point(uint64_t (*rnd)(void), int where, int Y, uint32_t *n, float *x) {
  /* the zeros in S as polynomials of q = n^(-2/3) */
  static const double Z[4][9] = {
      {3.71151416298, 5.510134953243, 3.826603800633, 0.8711268798698, -0.2584429095739, -0.02358920428094, 0.07109429686859, -0.03173714425422, 0.01613091546976},
      {1.617233034931, 0.7988410449246, 0.01529871663208, -0.05839230570571, 0.01373676870792, 0.006907620723528, -0.00552527331857, 0.01119251927949, -0.01967259399301},
      {1.86315360444, 1.388536539823, 0.5090249900492, 0.07804653589142, -0.007307418264855, -0.006216005625016, 0.004085729860759, -0.009500931843874, 0.01329691958837},
      {3.64219596586, 5.196412725916, 3.307524278689, 0.5640151523359, -0.1922885209351, 0.05335010399824, 0.01900387524586, -0.08080250030104, 0.09594765982256}};
  double best = 1e9, e = 4 + 28 * ((rnd() >> 11) * 0x1p-53);
  int zero = where == 3 || where == 4;
  for (int k = 0; k < 64; k++) {
    double m = floor(exp2(e) * (zero ? 0.75 + 0.5 * ((rnd() >> 11) * 0x1p-53) : 1)), S;
    if (m < 16) m = 16;
    if (m > 4294967295.0) m = 4294967295.0;
    double q = 1 / cbrt(m * m);
    if (zero) {
      const double *c = Z[2 * Y + where - 3];
      S = c[8];
      for (int i = 7; i >= 0; i--) S = S * q + c[i];
    } else S = where == 0 ? cbrt(100) : where == 1 ? -cbrt(16) : where == 2 ? -2.5344 + 0.9 * (double)(1 + rnd() % 7) : -cbrt(16) + (cbrt(16) + cbrt(100)) * ((rnd() >> 11) * 0x1p-53);
    float v = (float)(m * sqrt(1 + q * S));
    if (!zero) {
      int steps = (int)(rnd() & 7) - 4;
      for (; steps > 0; steps--) v = nextafterf(v, INFINITY);
      for (; steps < 0; steps++) v = nextafterf(v, 0);
    }
    double s = ((double)v - m) * ((double)v + m), m4 = m * m * (m * m);
    if (s >= 64 && s * s * s >= 100 * m4) continue;
    if (s < 0 && -s * s * s >= 16 * m4) continue;
    double d = fabs(s * q * q - S);
    if (!zero || d < best) { best = d; *n = (uint32_t)m; *x = v; }
    if (!zero) return 1;
  }
  return best < 1e9;
}
#endif
