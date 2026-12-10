"""Test the designated signed hull at all admissible primes for Nitaj's Table II."""

from math import gcd, prod

from screen_rational_triples import (
    factorizations, log_term_numerator, product_at_most_one, shell_terms_hold,
)

# Each entry gives the published prime factorizations of a, b, and c = a+b.
# https://nitaj.users.lmno.cnrs.fr/abc.html (Table II)
TRIPLES = [
    ({13: 1, 19: 6}, {2: 30, 5: 1}, {3: 13, 11: 2, 31: 1}),
    ({2: 5, 11: 2, 19: 9}, {5: 15, 37: 2, 47: 1}, {3: 7, 7: 11, 743: 1}),
    ({2: 19, 13: 1, 103: 1}, {7: 11}, {3: 11, 5: 3, 11: 2}),
    ({19: 8, 43: 4, 149: 2}, {2: 15, 5: 23, 101: 1}, {3: 13, 13: 1, 29: 2, 37: 6, 911: 1}),
    ({2: 35, 7: 2, 17: 2, 19: 1}, {3: 27, 107: 2}, {5: 15, 37: 2, 2311: 1}),
    ({3: 18, 23: 1, 2269: 1}, {17: 3, 29: 1, 31: 8}, {2: 10, 5: 2, 7: 15}),
    ({17: 4, 79: 3, 211: 1}, {2: 29, 23: 1, 29: 2}, {5: 19}),
    ({5: 14, 19: 1}, {2: 5, 3: 1, 7: 13}, {11: 7, 37: 2, 353: 1}),
    ({2: 7, 5: 4, 7: 22}, {19: 4, 37: 1, 47: 4, 53: 6}, {3: 14, 11: 1, 13: 9, 191: 1, 7829: 1}),
    ({3: 21}, {7: 2, 11: 6, 199: 1}, {2: 1, 13: 8, 17: 1}),
]


def field_independent_margin(factors, ell):
    """Exact sign certificate using the full torsion at every odd pole."""
    # The denominator 6*ell clears all local fractions and the archimedean half.
    denominator = 6 * ell
    powers = {}
    for p, exponent in factors.items():
        if p == 2:
            continue
        index = 3 * ell // gcd(3 * ell, exponent)
        numerator = log_term_numerator(p, index) * (denominator // index)
        marked_cost = exponent if p != ell and exponent % ell else 0
        powers[p] = denominator * (ell + 1) * marked_cost - 3 * (ell + 5) * numerator
    powers[3] = powers.get(3, 0) - 3 * denominator * (ell + 5)
    powers[2] = -3 * denominator * (ell + 1) // 2
    return product_at_most_one(powers)


def screen_table():
    floor = 101
    max_base = max(p for row in TRIPLES for fs in row for p in fs)
    primes = factorizations(max(floor, max_base))[1]
    small_primes = [ell for ell in primes if 7 <= ell < floor]
    for number, row in enumerate(TRIPLES, 1):
        a, b, c = (prod(p**v for p, v in fs.items()) for fs in row)
        assert a + b == c and gcd(a, b) == 1
        assert all(p in primes and 0 < v < floor for fs in row for p, v in fs.items())
        factors = row[0] | row[1] | row[2]
        improved, inadmissible = [], []
        for ell in [5, *small_primes]:
            if not field_independent_margin(factors, ell):
                raise ValueError(f"Unresolved field-independent margin at row {number}, ell={ell}")
        for ell in small_primes:
            retained = {p: v for p, v in factors.items() if p not in (2, ell)}
            # MarkedLegendre bounds the Tate degree on this entire eligible
            # set and keeps its shell contributions for every permitted marking.
            eligible = {p: v for p, v in retained.items() if v % ell}
            if not shell_terms_hold(eligible, ell, positive_hull=True, square_roots=True):
                raise ValueError(f"Unresolved eligible-set arithmetic at row {number}, ell={ell}")
            if shell_terms_hold(retained, ell, positive_hull=True):
                continue
            if shell_terms_hold(retained, ell, positive_hull=True, square_roots=True):
                improved.append(ell)
                continue
            witness = next((p for p, v in retained.items() if v % ell == 0), None)
            if witness is None:
                raise ValueError(f"Unresolved small pair at row {number}, ell={ell}")
            inadmissible.append((ell, witness))

        # Beyond the floor, ell can remove at most one prime factor. Check all
        # possible retained sets, including the case ell does not divide abc.
        for excluded in [None] + [p for p in factors if p >= floor]:
            powers = {p: floor * v - 3 * log_term_numerator(p, floor)
                      for p, v in factors.items() if p not in (2, excluded)}
            if not product_at_most_one(powers):
                raise ValueError(f"Unresolved tail at row {number}, omitted prime {excluded}")
        print(f"Row {number}: doubled-index successes {improved}, "
              f"remaining pairs excluded by standard marking (ell, witness prime) {inadmissible}; "
              "all fields and markings covered from ell=5 through the tail")


if __name__ == "__main__":
    screen_table()
