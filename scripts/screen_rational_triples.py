"""Search for rational triples outside the proved Step (xi) shell bounds."""

import argparse
from fractions import Fraction
from math import gcd, lcm, prod


def factorizations(limit):
    factors = [{} for _ in range(limit + 1)]
    primes = []
    for p in range(2, limit + 1):
        if factors[p]:
            continue
        primes.append(p)
        for multiple in range(p, limit + 1, p):
            exponent = 1
            quotient = multiple // p
            while quotient % p == 0:
                exponent += 1
                quotient //= p
            factors[multiple][p] = exponent
    return factors, primes


def shell_sum_holds(factors, ell):
    """Test rationalThetaData_exact_of_shell_sum by exact integer powers."""
    # The theorem compares k sum v_p log p with 3(ell+5) sum max(A_p,B_p).
    # A_p=(1-1/ell)log p, B_p=log ell-(log p)/p. Collect the coefficients
    # of log p in the left side minus the right side.
    k = Fraction(ell * ell + ell - 12, ell)
    scale = 3 * (ell + 5)
    coefficients = {ell: Fraction(0)}
    for p, exponent in factors.items():
        coefficients[p] = k * exponent
        # For p >= ell^2, A_p >= (log p)/2 >= log ell >= B_p.
        use_first = p >= ell**2 or product_at_most_one({p: -((ell - 1) * p + ell), ell: ell * p})
        if use_first:
            coefficients[p] -= scale * Fraction(ell - 1, ell)
        else:
            coefficients[p] += Fraction(scale, p)
            coefficients[ell] -= scale

    denominator = lcm(*(x.denominator for x in coefficients.values()))
    powers = {p: int(x * denominator) for p, x in coefficients.items()}
    return product_at_most_one(powers)


def product_at_most_one(powers):
    """Compare a product of distinct prime powers with one, using integers."""
    powers = {p: e for p, e in powers.items() if e}
    if not powers:
        return True
    # Bound k log_2(p) by the neighboring integer powers of two. Unique
    # factorization rules out equality here, so refinement always terminates.
    k = 8
    while True:
        lower = upper = 0
        for p, e in powers.items():
            value = p**k
            floor = value.bit_length() - 1
            ceil = floor if value == 1 << floor else floor + 1
            lower += min(e * floor, e * ceil)
            upper += max(e * floor, e * ceil)
        if upper <= 0:
            return True
        if lower > 0:
            return False
        k *= 2


def log_term_numerator(p, index):
    """Return index times the largest term 1+j-p^j/index, using integers."""
    j, prime_power = 0, 1
    while (p - 1) * prime_power < index:
        j += 1
        prime_power *= p
    return index * (1 + j) - prime_power


def shell_terms_hold(factors, ell, *, positive_hull=False, square_roots=False):
    """Test the input comparison or strict hull positivity at the maximizing exponents."""
    # All local denominators divide the chosen common denominator.
    denominator = 2 * ell if square_roots else ell
    coefficient = denominator * (ell + 1)
    if not positive_hull:
        coefficient -= 12 * (denominator // ell)
    powers = {}
    for p, exponent in factors.items():
        index = 2 * ell if square_roots and exponent % 2 and p != 2 * ell + 1 else ell
        numerator = log_term_numerator(p, index) * (denominator // index)
        powers[p] = coefficient * exponent - 3 * (ell + 5) * numerator
    if positive_hull:
        # The strict margin comes from π > 3 in the archimedean shell.
        powers[3] = powers.get(3, 0) - 3 * denominator * (ell + 5)
        powers[2] = -3 * denominator * (ell + 1) // 2
    return product_at_most_one(powers)


def screen(limit, *, positive_hull=False):
    factors, primes = factorizations(limit)
    odd_part = [prod(p**v for p, v in fs.items() if p != 2) for fs in factors]
    odd_radical = [prod(p for p in fs if p != 2) for fs in factors]
    small_candidates = [p for p in primes if p >= 7 and p**3 < 8 * limit]
    triples = shell_tests = 0
    survivors = []
    for c in range(2, limit + 1):
        # Larger admissible primes satisfy rationalThetaData_exact_of_sum_le_aux_cube.
        small_primes = [p for p in small_candidates if p**3 < 8 * c]
        for a in range(1, c // 2 + 1):
            b = c - a
            if gcd(a, b) != 1:
                continue
            triples += 1
            if not small_primes:
                continue
            odd = odd_part[a] * odd_part[b] * odd_part[c]
            rad = odd_radical[a] * odd_radical[b] * odd_radical[c]
            # Removing ell^v increases odd/rad^3 by at most ell^2 (v >= 1).
            if odd * small_primes[-1] ** 2 <= rad**3:
                continue
            # The three integers are pairwise coprime.
            all_factors = factors[a] | factors[b] | factors[c]
            for ell in small_primes:
                retained = {p: v for p, v in all_factors.items() if p not in (2, ell)}
                if prod(p**v for p, v in retained.items()) <= prod(retained) ** 3:
                    continue
                if all(v <= 3 or 8 * p**v <= ell**3 for p, v in retained.items()):
                    continue
                shell_tests += 1
                if not positive_hull and shell_sum_holds(retained, ell):
                    continue
                if not shell_terms_hold(retained, ell, positive_hull=positive_hull,
                                        square_roots=positive_hull):
                    survivors.append((a, b, c, ell))
    return triples, shell_tests, survivors


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-sum", type=int, default=1000)
    parser.add_argument("--positive-hull", action="store_true",
                        help="certify the designated signed hull is strictly positive")
    args = parser.parse_args()
    limit = args.max_sum
    if limit < 2:
        parser.error("--max-sum must be at least 2")
    triples, shell_tests, survivors = screen(limit, positive_hull=args.positive_hull)
    print(f"Primitive positive triples with a <= b and a+b <= {limit}: {triples}")
    print(f"Triple/prime pairs requiring the logarithmic shell test: {shell_tests}")
    print(f"Pairs outside the sufficient bounds: {len(survivors)}")
    for a, b, c, ell in survivors:
        print(f"{a} + {b} = {c}, ell = {ell}")
