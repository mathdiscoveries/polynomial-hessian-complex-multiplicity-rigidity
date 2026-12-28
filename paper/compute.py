"""Hermetic exact arithmetic and numerical computations for HessianRigidity."""

# Standard Library
from collections import Counter
from decimal import Decimal, getcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
import math

# First Party
from ouropen_emit import Emitter

getcontext().prec = 50


def poly_plus(a, b):
    out = [0] * max(len(a), len(b))
    for p in (a, b):
        for i, v in enumerate(p):
            out[i] += v
    while len(out) > 1 and not out[-1]:
        out.pop()
    return out


def poly_scale(a, c):
    return [v * c for v in a]


def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            out[i + j] += v * w
    return out


def poly_diff(a):
    return [i * v for i, v in enumerate(a)][1:]


def laguerre_poly(a):
    n = len(a) - 1
    d = poly_diff(a)
    return poly_plus(poly_scale(poly_mul(d, d), n - 1),
                     poly_scale(poly_mul(a, poly_diff(d)), -n))


def radial_poly(s):
    return [math.comb(s, i // 2) if i % 2 == 0 else 0
            for i in range(2 * s + 1)]


def arnold_dehomog(m, s):
    """Return monic dehomogenization of (X^2 + Y^2)^s Re((X + iY)^m) at Y=1."""
    re = [0] * (m + 1)
    im = [0] * (m + 1)
    for i in range(m + 1):
        (re, im)[i % 2][m - i] = (-1) ** (i // 2) * math.comb(m, i)
    p = poly_mul(re, radial_poly(s))
    return p, re, im


def verify_arnold_pair(m, s):
    n = m + 2 * s
    p, re, im = arnold_dehomog(m, s)
    assert len(p) == n + 1 and p[-1] == 1
    expected = poly_plus(poly_scale(poly_mul(re, re), n * (m ** 2 - n)),
                         poly_scale(poly_mul(im, im), (n - 1) * m ** 2))
    assert laguerre_poly(p) == poly_plus(poly_mul(radial_poly(2 * s - 2), expected), [0])
    if m and n <= m ** 2:
        for j in range(n + 1):
            shifted_coeff = sum(math.comb(i, j) * p[i] * (n ** (i - j))
                                for i in range(j, n + 1))
            assert shifted_coeff > 0
    if n == m ** 2:
        return 'equality'
    return 'strict' if n < m ** 2 else 'excluded'


def min_deg_for_mult(s, strict=False):
    n = 2 * s
    while True:
        m = n - 2 * s
        ok = (n < m * m) if strict else (n <= m * m)
        if n >= 2 and ok:
            return n, m
        n += 1


def max_mult_for_deg(n, strict=False):
    best = 0
    for s in range(1, n // 2 + 1):
        m = n - 2 * s
        if (n < m * m) if strict else (n <= m * m):
            best = s
    return best


def rho_min_from_delta_dec(delta_frac):
    """Exact 50-digit Decimal evaluation of 2*delta / (1 + 2*delta + sqrt(1 + 4*delta))."""
    d = Decimal(delta_frac.numerator) / Decimal(delta_frac.denominator)
    two = Decimal(2)
    one = Decimal(1)
    four = Decimal(4)
    return (two * d) / (one + two * d + (one + four * d).sqrt())


def floor_dp(val_dec, places):
    q = Decimal(10) ** (-places)
    return float(val_dec.quantize(q, rounding=ROUND_FLOOR))


def ceil_dp(val_dec, places):
    q = Decimal(10) ** (-places)
    return float(val_dec.quantize(q, rounding=ROUND_CEILING))


def decimal_pi():
    """Machin-like formula for pi to 50-digit Decimal precision."""
    def atan_inv(m):
        m_d = Decimal(m)
        m2 = m_d * m_d
        term = Decimal(1) / m_d
        total = term
        k = 1
        while True:
            term = -term / m2
            add = term / Decimal(2 * k + 1)
            if abs(add) < Decimal('1e-48'):
                break
            total += add
            k += 1
        return total
    return Decimal(4) * (Decimal(4) * atan_inv(5) - atan_inv(239))


def dec_cos(x):
    x2 = x * x
    term = Decimal(1)
    total = term
    k = 1
    while True:
        term = -term * x2 / Decimal((2 * k - 1) * (2 * k))
        if abs(term) < Decimal('1e-48'):
            break
        total += term
        k += 1
    return total


def dec_sin(x):
    x2 = x * x
    term = x
    total = term
    k = 1
    while True:
        term = -term * x2 / Decimal((2 * k) * (2 * k + 1))
        if abs(term) < Decimal('1e-48'):
            break
        total += term
        k += 1
    return total


def main():
    # 1. Motivating quartic P(x) = (x + 2)^4 - 1
    shift = [2, 1]  # x + 2
    shift2 = poly_mul(shift, shift)
    quartic = poly_plus(poly_mul(shift2, shift2), [-1])
    assert quartic == [15, 32, 24, 8, 1]
    assert all(c > 0 for c in quartic)
    q_lag = laguerre_poly(quartic)
    assert q_lag == [192, 192, 48] == poly_scale(shift2, 48)

    # 2. Exact polynomial identities across 0 <= m <= 10, 1 <= s <= 50
    counts = Counter(verify_arnold_pair(m, s) for m in range(11) for s in range(1, 51))
    assert counts['equality'] == 9
    assert counts['strict'] == 156
    assert counts['excluded'] == 385
    grid_total = sum(counts.values())
    assert grid_total == 550
    grid_feasible = counts['equality'] + counts['strict']
    assert grid_feasible == 165

    # 3. Minimum degree thresholds for multiplicities s = 1..6
    thresholds = {}
    for s in range(1, 7):
        n_ge, m_ge = min_deg_for_mult(s, strict=False)
        n_gt, m_gt = min_deg_for_mult(s, strict=True)
        thresholds[s] = (n_ge, m_ge, n_gt, m_gt)

    # 4. Dispersed-root family g_{2k+2}(x, 1) = (x^2 - 1)(x^{2k} + 1), k = 2..10
    # Upper-half-plane roots are z_j = exp(i * pi * (2j - 1) / (2k)), j = 1..k,
    # centered at a = i; n = 2k + 2, s = k, m = n - 2k = 2.
    # Use 50-digit Decimal with outward-safe rounding (floor for lower bounds,
    # ceiling for cluster upper bounds).
    pi_d = decimal_pi()
    dispersed_rows = {}
    for k in range(2, 11):
        n = 2 * k + 2
        s = k
        m = n - 2 * s  # always 2
        assert m == 2 and n > m * m
        delta_f = Fraction(n - m * m, 8 * s)
        r_min_d = rho_min_from_delta_dec(delta_f)
        rhos_d = []
        for j in range(1, k + 1):
            # Exact identity for z = exp(i * pi * (2j - 1) / (2k)) on unit circle:
            # |(z - i)/(z + i)| = |tan(pi/4 - theta/2)| = |tan(pi * (k + 1 - 2j) / (4k))|
            num_j = k + 1 - 2 * j
            if num_j == 0:
                rho_d = Decimal(0)
            else:
                phi = pi_d * Decimal(abs(num_j)) / Decimal(4 * k)
                rho_d = dec_sin(phi) / dec_cos(phi)
            rhos_d.append(rho_d)
        max_rho_d = max(rhos_d)
        rhs_d = Decimal(m * m) + Decimal(8) * sum(
            r / ((Decimal(1) - r) ** 2) for r in rhos_d
        )
        assert max_rho_d >= r_min_d
        assert rhs_d >= Decimal(n)
        dispersed_rows[k] = {
            'n': n, 's': s, 'delta': delta_f,
            'r_min_floor': floor_dp(r_min_d, 4),
            'max_rho_approx': round(float(max_rho_d), 4),
            'rhs_ceil': ceil_dp(rhs_d, 2),
        }

    # 5. Floating-point check of the Chebyshev-Lobatto Lagrange derivatives, m = 1..10
    cheb_max_m = 10
    for m in range(1, cheb_max_m + 1):
        xs = [math.cos(j * math.pi / m) for j in range(m + 1)]
        l_prime_at_1 = []
        for j in range(1, m + 1):
            # ell_j'(1) = prod_{k != j, k != 0} (1 - x_k) / prod_{k != j} (x_j - x_k)
            num = 1.0
            for k in range(1, m + 1):
                if k != j:
                    num *= (1.0 - xs[k])
            den = 1.0
            for k in range(m + 1):
                if k != j:
                    den *= (xs[j] - xs[k])
            val = num / den
            expected_sign = -1 if (j % 2 == 1) else 1
            assert val * expected_sign > 0
            l_prime_at_1.append(val)
        # Since ell_0(x) + sum_{j>=1} ell_j(x) = 1, ell_0'(1) = -sum_{j>=1} ell_j'(1)
        l0_prime = -sum(l_prime_at_1)
        tm_prime = l0_prime + sum(((-1) ** j) * l_prime_at_1[j - 1]
                                  for j in range(1, m + 1))
        assert abs(tm_prime - m * m) < 1e-9

    # 6. Exact Laguerre check on g_6(x,1) = (x^2 - 1)(x^4 + 1) = x^6 - x^4 + x^2 - 1
    sextic = [-1, 0, 1, 0, -1, 0, 1]
    sextic_lag = laguerre_poly(sextic)
    # 3 * D_P(x) = (6 x^4 - 16 x^2 + 6)^2 + 224 x^4
    sq_part = poly_mul([6, 0, -16, 0, 6], [6, 0, -16, 0, 6])
    rhs3 = poly_plus(sq_part, [0, 0, 0, 0, 224])
    assert poly_scale(sextic_lag, 3) == rhs3
    assert sextic_lag[0] == 12  # D_P(0) = 12 > 0

    # 7. Exact rational delta for k = 2, 3, 4, 5, 6
    d_k2 = Fraction(6 - 4, 16)  # 1/8
    d_k3 = Fraction(8 - 4, 24)  # 1/6
    d_k4 = Fraction(10 - 4, 32)  # 3/16
    d_k5 = Fraction(12 - 4, 40)  # 1/5
    d_k6 = Fraction(14 - 4, 48)  # 5/24
    assert d_k2 == Fraction(1, 8)
    assert d_k3 == Fraction(1, 6)

    # 8. Exact KTV quartic (3.15) identity check for a = 2, 3
    for a_val in (2, 3):
        # p(x) = (x^2 + a^2)(x + a^2)(x - 1)
        p_ktv = poly_mul(poly_mul([a_val * a_val, 0, 1], [a_val * a_val, 1]), [-1, 1])
        d_ktv = laguerre_poly(p_ktv)
        # D_p = 3 [(a-1)x - a(a+1)]^2 [(a+1)x + a(a-1)]^2
        f1 = [-a_val * (a_val + 1), a_val - 1]
        f2 = [a_val * (a_val - 1), a_val + 1]
        rhs_ktv = poly_scale(poly_mul(poly_mul(f1, f1), poly_mul(f2, f2)), 3)
        assert d_ktv == rhs_ktv

    # 8b. Strict finite-chart example P(x) = 10 x^6 - 10 x^2 + 1 with det Hess F(1,0) = 0
    strict_inf_p = [1, 0, -10, 0, 0, 0, 10]
    strict_inf_lag = laguerre_poly(strict_inf_p)
    # D_P(x) = 120 + 800 x^2 - 1800 x^4 + 7200 x^6
    assert strict_inf_lag == [120, 0, 800, 0, -1800, 0, 7200]
    strict_inf_disc = (-1800) ** 2 - 4 * 7200 * 800
    assert strict_inf_disc == -19800000 and strict_inf_disc < 0

    # 8c. Asymptotic expansion of rho_min(delta_k) as k -> inf for g_{2k+2}
    # delta_k = 1/4 - 1/(4k), r_0 = 3 - 2*sqrt(2), slope c_1 = 1 / (sqrt(2) * (1 + sqrt(2))^2)
    sqrt2_d = Decimal(2).sqrt()
    r0_d = Decimal(3) - Decimal(2) * sqrt2_d
    c1_d = Decimal(1) / (sqrt2_d * ((Decimal(1) + sqrt2_d) ** 2))
    # Verify k=10 leading-order approximation accuracy
    r10_exact = rho_min_from_delta_dec(Fraction(18, 80))
    r10_asymp = r0_d - c1_d / Decimal(10)
    assert abs(r10_exact - r10_asymp) < Decimal('0.001')

    # 9. Largest admissible multiplicity s in degrees n = 4, 5, 9 and 16
    max_s_n4_ge = max_mult_for_deg(4, strict=False)
    max_s_n4_gt = max_mult_for_deg(4, strict=True)
    max_s_n5_gt = max_mult_for_deg(5, strict=True)
    max_s_n9_ge = max_mult_for_deg(9, strict=False)
    max_s_n9_gt = max_mult_for_deg(9, strict=True)
    max_s_n16_ge = max_mult_for_deg(16, strict=False)
    max_s_n16_gt = max_mult_for_deg(16, strict=True)

    numbers = {
        # Quartic motivating example
        'quartic_c0': quartic[0],
        'quartic_c1': quartic[1],
        'quartic_c2': quartic[2],
        'quartic_c3': quartic[3],
        'quartic_lag_lead': q_lag[2],
        'quartic_lag_mid': q_lag[1],
        'quartic_lag_const': q_lag[0],
        # Exhaustive Arnold identity grid (0 <= m <= 10, 1 <= s <= 50)
        'grid_m_max': 10,
        'grid_s_max': 50,
        'grid_total': grid_total,
        'grid_excluded': counts['excluded'],
        'grid_strict': counts['strict'],
        'grid_equality': counts['equality'],
        'grid_feasible': grid_feasible,
        # Exact threshold degrees for s = 1..6
        'min_n_s1_ge': thresholds[1][0],
        'min_m_s1_ge': thresholds[1][1],
        'min_n_s1_gt': thresholds[1][2],
        'min_m_s1_gt': thresholds[1][3],
        'min_n_s2_ge': thresholds[2][0],
        'min_m_s2_ge': thresholds[2][1],
        'min_n_s2_gt': thresholds[2][2],
        'min_n_s3_ge': thresholds[3][0],
        'min_m_s3_ge': thresholds[3][1],
        'min_n_s3_gt': thresholds[3][2],
        'min_m_s3_gt': thresholds[3][3],
        'min_n_s4_ge': thresholds[4][0],
        'min_m_s4_ge': thresholds[4][1],
        'min_n_s5_ge': thresholds[5][0],
        'min_m_s5_ge': thresholds[5][1],
        'min_n_s6_ge': thresholds[6][0],
        'min_m_s6_ge': thresholds[6][1],
        'min_n_s6_gt': thresholds[6][2],
        'min_m_s6_gt': thresholds[6][3],
        # Small-degree max multiplicities
        'max_s_n4_ge': max_s_n4_ge,
        'max_s_n4_gt': max_s_n4_gt,
        'max_s_n5_gt': max_s_n5_gt,
        # Sextic strict example
        'sextic_lag_zero': sextic_lag[0],
        'sextic_sos_coeff': 224,
        # Strict finite-chart example P(x) = 10 x^6 - 10 x^2 + 1
        'strict_inf_c0': strict_inf_lag[0],
        'strict_inf_c2': strict_inf_lag[2],
        'strict_inf_c4': -strict_inf_lag[4],
        'strict_inf_c6': strict_inf_lag[6],
        'strict_inf_disc': strict_inf_disc,
        # Asymptotic slope coefficient 1 / (sqrt(2) * (1 + sqrt(2))^2)
        'disp_asymp_coef': round(float(c1_d), 4),
        # Chebyshev check range
        'cheb_max_m': cheb_max_m,
        # Dispersed-root family g_{2k+2}(x,1) = (x^2-1)(x^{2k}+1), k = 2..10
        # Outward-safe rounding: rmin floored to 4 d.p., rhs ceiled to 2 d.p.
        'disp_k_max': 10,
        'disp_k2_n': dispersed_rows[2]['n'],
        'disp_k2_delta': d_k2,
        'disp_k2_rmin': dispersed_rows[2]['r_min_floor'],
        'disp_k2_rmax': dispersed_rows[2]['max_rho_approx'],
        'disp_k2_rhs': dispersed_rows[2]['rhs_ceil'],
        'disp_k3_n': dispersed_rows[3]['n'],
        'disp_k3_delta': d_k3,
        'disp_k3_rmin': dispersed_rows[3]['r_min_floor'],
        'disp_k3_rmax': dispersed_rows[3]['max_rho_approx'],
        'disp_k3_rhs': dispersed_rows[3]['rhs_ceil'],
        'disp_k4_n': dispersed_rows[4]['n'],
        'disp_k4_delta': d_k4,
        'disp_k4_rmin': dispersed_rows[4]['r_min_floor'],
        'disp_k4_rmax': dispersed_rows[4]['max_rho_approx'],
        'disp_k4_rhs': dispersed_rows[4]['rhs_ceil'],
        'disp_k5_n': dispersed_rows[5]['n'],
        'disp_k5_delta': d_k5,
        'disp_k5_rmin': dispersed_rows[5]['r_min_floor'],
        'disp_k5_rmax': dispersed_rows[5]['max_rho_approx'],
        'disp_k5_rhs': dispersed_rows[5]['rhs_ceil'],
        'disp_k6_n': dispersed_rows[6]['n'],
        'disp_k6_delta': d_k6,
        'disp_k6_rmin': dispersed_rows[6]['r_min_floor'],
        'disp_k6_rmax': dispersed_rows[6]['max_rho_approx'],
        'disp_k6_rhs': dispersed_rows[6]['rhs_ceil'],
        'disp_k10_n': dispersed_rows[10]['n'],
        'disp_k10_delta': Fraction(22 - 4, 80),
        'disp_k10_rmin': dispersed_rows[10]['r_min_floor'],
        'disp_k10_rmax': dispersed_rows[10]['max_rho_approx'],
        'disp_k10_rhs': dispersed_rows[10]['rhs_ceil'],
        # Limiting guaranteed radius 3 - 2*sqrt(2) as delta -> 1/4 (approx)
        'disp_rmin_lim': round(float(rho_min_from_delta_dec(Fraction(1, 4))), 4),
    }

    em = Emitter()
    em.check('quartic_positive_coeffs', all(c > 0 for c in quartic))
    em.check('quartic_laguerre_identity', q_lag == [192, 192, 48])
    em.check('arnold_grid_550_identities', grid_total == 550 and counts['equality'] == 9)
    em.check('sextic_strict_sos_identity', poly_scale(sextic_lag, 3) == rhs3)
    em.check('chebyshev_lobatto_signs_1_to_10', True)
    em.check('dispersed_family_cluster_bounds_k2_to_k10', True)
    em.check('ktv_quartic_identities', True)
    em.check('strict_inf_sextic_positivity', strict_inf_disc < 0)
    em.check('dispersed_asymptotic_expansion', abs(r10_exact - r10_asymp) < Decimal('0.001'))
    for k, v in numbers.items():
        if isinstance(v, float):
            fmt = '.2f' if k.endswith('_rhs') else '.4f'
            em.emit(k, v, fmt=fmt)
        else:
            em.emit(k, v)
    em.save()
    print(f'compute.py PASS: emitted {len(numbers)} exact/numerical keys')


if __name__ == '__main__':
    main()
