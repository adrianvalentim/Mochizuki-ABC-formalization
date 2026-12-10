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
        use_first = p >= ell**2 or p ** ((ell - 1) * p + ell) >= ell ** (ell * p)
        if use_first:
            coefficients[p] -= scale * Fraction(ell - 1, ell)
        else:
            coefficients[p] += Fraction(scale, p)
            coefficients[ell] -= scale

    denominator = lcm(*(x.denominator for x in coefficients.values()))
    powers = {p: int(x * denominator) for p, x in coefficients.items()}
    lhs = prod(p**e for p, e in powers.items() if e > 0)
    rhs = prod(p**-e for p, e in powers.items() if e < 0)
    return lhs <= rhs


def screen(limit):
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
                if not shell_sum_holds(retained, ell):
                    survivors.append((a, b, c, ell))
    return triples, shell_tests, survivors


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-sum", type=int, default=1000)
    limit = parser.parse_args().max_sum
    if limit < 2:
        parser.error("--max-sum must be at least 2")
    triples, shell_tests, survivors = screen(limit)
    print(f"Primitive positive triples with a <= b and a+b <= {limit}: {triples}")
    print(f"Triple/prime pairs requiring the logarithmic shell test: {shell_tests}")
    print(f"Pairs outside the sufficient bounds: {len(survivors)}")
    for a, b, c, ell in survivors:
        print(f"{a} + {b} = {c}, ell = {ell}")
