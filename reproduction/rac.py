"""Binary Hamming RACs with private encoding or a shared syndrome.

Bit i is the coefficient of z**i, with coordinate numbering starting at zero.
Only the Python standard library is needed for the numerical results.
"""
import csv
import json
import math
from collections import Counter
from fractions import Fraction
from pathlib import Path
from random import Random

HERE = Path(__file__).resolve().parent
GENERATOR = (1 << 9) | (1 << 4) | 1
GENERATOR_15 = (1 << 4) | (1 << 1) | 1


def support(word):
    """Yield the positions of the set bits in increasing order."""
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def quotient_remainder(word, generator):
    quotient = 0
    while word.bit_length() >= generator.bit_length():
        shift = word.bit_length() - generator.bit_length()
        quotient |= 1 << shift
        word ^= generator << shift
    return quotient, word


class HammingRAC:
    """The column order sets the physical coordinate labels of the code."""

    def __init__(self, k, copies=1, cyclic_generator=None, *, systematic_storage=False):
        self.k = k
        self.copies = copies
        self.n = copies * (2**k - 1)
        self.m = self.n - k
        self.quotient_generator = None if systematic_storage else cyclic_generator
        if cyclic_generator is None:
            self.columns = [a for a in range(1, 2**k) for _ in range(copies)]
        else:
            self.columns = [quotient_remainder(1 << i, cyclic_generator)[1]
                            for i in range(self.n)]
        self.by_label = [[] for _ in range(2**k)]
        for i, label in enumerate(self.columns):
            self.by_label[label].append(i)
        self.checks = [self.by_label[1 << j][0] for j in range(k)]
        check_positions = set(self.checks)
        self.information = [i for i in range(self.n) if i not in check_positions]

    def syndrome(self, word):
        result = 0
        for i in support(word):
            result ^= self.columns[i]
        return result

    def corrections(self, syndrome):
        if syndrome == 0:
            return [0]
        masks = [1 << i for i in self.by_label[syndrome]]
        for a in range(1, 2**self.k):
            partner = a ^ syndrome
            if a < partner:
                for i, j in zip(self.by_label[a], self.by_label[partner]):
                    masks.append((1 << i) | (1 << j))
        return masks

    def store(self, codeword):
        if self.quotient_generator is not None:
            return quotient_remainder(codeword, self.quotient_generator)[0]
        return sum(((codeword >> i) & 1) << j
                   for j, i in enumerate(self.information))

    def addresses(self, coordinate):
        if self.quotient_generator is not None:
            return [coordinate - tap for tap in support(self.quotient_generator)
                    if 0 <= coordinate - tap < self.m]
        if coordinate in self.checks:
            row = self.checks.index(coordinate)
            return [j for j, i in enumerate(self.information)
                    if (self.columns[i] >> row) & 1]
        return [self.information.index(coordinate)]

    def read(self, message, coordinate):
        bit = 0
        for j in self.addresses(coordinate):
            bit ^= (message >> j) & 1
        return bit

    def encode(self, word, rng):
        correction = rng.choice(self.corrections(self.syndrome(word)))
        return self.store(word ^ correction)

    def shared_mask(self, seed):
        return 1 << self.by_label[seed][0] if seed else 0

    def shared_codewords(self, word, seed):
        """Equiprobable nearest codewords after applying the public mask."""
        masked = word ^ self.shared_mask(seed)
        z = self.syndrome(masked)
        if z == 0:
            return [masked]
        return [masked ^ (1 << i) for i in self.by_label[z]]

    def encode_shared(self, word, seed, rng):
        return self.store(rng.choice(self.shared_codewords(word, seed)))

    def read_shared(self, message, coordinate, seed):
        return self.read(message, coordinate) ^ ((self.shared_mask(seed) >> coordinate) & 1)


def binary_entropy(p):
    if p == 0 or p == 1:
        return 0.0
    return -p * math.log2(p) - (1-p) * math.log2(1-p)


def inverse_entropy_lower(h):
    """Solution in [0, 1/2] of h2(q) = h."""
    if h == 0 or h == 1:
        return h / 2
    lo, hi = 0.0, 0.5
    for _ in range(60):
        mid = (lo + hi) / 2
        if binary_entropy(mid) < h:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2



def pauli_weight_one_opt(n, m):
    """Exact Pauli-weight-one uniform-average and shared-randomness optimum for m <= n <= 3m."""
    q = n // m
    a = n - q * m
    return 0.5 + ((m - a) * math.sqrt(q) + a * math.sqrt(q + 1)) / (2 * n)


def square_probability(n, m):
    return (1 + math.sqrt(m/n)) / 2


def bare_success(p, eta, width):
    return (1 + (2*p - 1) * (1 - 2*eta)**width) / 2


def crossing(n, m, p, width):
    return -math.expm1(math.log(math.sqrt(m/n)/(2*p - 1))/width) / 2


def write_csv(filename, rows):
    with (HERE / filename).open("w", newline="", encoding="utf-8") as out:
        writer = csv.DictWriter(out, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def exhaustive_errors(k, copies):
    code = HammingRAC(k, copies)
    private_worst = Fraction(0)
    shared_worst = Fraction(0)
    for x in range(2**code.n):
        private_masks = code.corrections(code.syndrome(x))
        private_errors = Counter()
        for mask in private_masks:
            message = code.store(x ^ mask)
            for i in range(code.n):
                private_errors[i] += code.read(message, i) != ((x >> i) & 1)
        private_worst = max(private_worst, Fraction(max(private_errors.values()), len(private_masks)))
        shared_errors = [Fraction(0)] * code.n
        for seed in range(2**k):
            words = code.shared_codewords(x, seed)
            mass = Fraction(1, 2**k * len(words))
            for c in words:
                message = code.store(c)
                for i in range(code.n):
                    if code.read_shared(message, i, seed) != ((x >> i) & 1):
                        shared_errors[i] += mass
        shared_worst = max(shared_worst, max(shared_errors))
    assert private_worst == Fraction(2, code.n + copies)
    assert shared_worst == Fraction(1, code.n + copies)
    return {"n": code.n, "m": code.m, "inputs": 2**code.n,
            "private_error": str(private_worst), "shared_error": str(shared_worst)}


def verify_weighted_distance(k, copies):
    """Minimum weighted distance to the fixed Hamming codebook in each exterior coset."""
    code = HammingRAC(k, copies)
    minima = [code.n + copies + 1] * (2**k)
    patterns = 0
    for mask in range(1, 2**code.n):
        label = code.syndrome(mask)
        if label:
            patterns += 1
            cost = sum(1 + int(code.columns[i] == label) for i in support(mask))
            minima[label] = min(minima[label], cost)
    assert set(minima[1:]) == {2}
    return {"n": code.n, "m": code.m, "exterior_error_patterns": patterns,
            "syndromes_checked": len(minima)-1, "minimum_weighted_distance": 2,
            "normalization": code.n + copies}


def verify_cyclic():
    code = HammingRAC(9, cyclic_generator=GENERATOR)
    assert sorted(code.columns) == list(range(1, 512))
    choices = set()
    for z in range(1, 512):
        corrections = code.corrections(z)
        assert all(code.syndrome(mask) == z for mask in corrections)
        counts = Counter(i for mask in corrections for i in support(mask))
        assert len(counts) == code.n and set(counts.values()) == {1}
        choices.add(len(corrections))
    assert choices == {256}
    systematic = HammingRAC(9, cyclic_generator=GENERATOR, systematic_storage=True)
    assert systematic.columns == code.columns
    # Each basis codeword is represented in both memories with the same physical coordinate labels.
    supports = [set() for _ in range(code.n)]
    for j in range(code.m):
        output = GENERATOR << j
        assert code.syndrome(output) == 0 and code.store(output) == (1 << j)
        systematic_message = systematic.store(output)
        reconstructed = sum(systematic.read(systematic_message, i) << i for i in range(code.n))
        assert reconstructed == output
        for i in support(output):
            supports[i].add(j)
    assert all(s == set(code.addresses(i)) for i, s in enumerate(supports))
    widths = {name: dict(sorted(Counter(len(c.addresses(i)) for i in range(c.n)).items()))
              for name, c in [("cyclic", code), ("systematic", systematic)]}
    # A complete encoding and individual reads use the same stored quotient.
    rng = Random(511)
    example = rng.getrandbits(code.n)
    message = code.encode(example, Random(255))
    systematic_message = systematic.encode(example, Random(255))
    recovered = sum(code.read(message, i) << i for i in range(code.n))
    systematic_recovered = sum(systematic.read(systematic_message, i) << i for i in range(code.n))
    assert systematic_recovered == recovered
    assert code.syndrome(recovered) == 0 and code.store(recovered) == message
    assert len(list(support(example ^ recovered))) <= 2
    example_queries = {i: {"cyclic": len(code.addresses(i)), "systematic": len(systematic.addresses(i))}
                       for i in [0, 9]}
    assert example_queries == {0: {"cyclic": 1, "systematic": 255},
                               9: {"cyclic": 3, "systematic": 1}}
    threshold = {name: crossing(511, 502, 255/256, max(counts))
                 for name, counts in widths.items()}
    return {"n": 511, "m": 502, "generator_taps": list(support(GENERATOR)),
            "syndromes_checked": 511, "choices_per_nonzero_syndrome": 256,
            "message_basis_vectors_checked": 502, "representations_compared_on_same_coordinates": True,
            "read_width_histograms": widths, "example_query_read_widths": example_queries,
            "private_success": "255/256", "shared_success": "511/512",
            "p_avg_one_opt": pauli_weight_one_opt(511, 502), "p_square": square_probability(511, 502),
            "shared_gain_over_weight_one": 511/512 - pauli_weight_one_opt(511, 502),
            "independent_flip_crossings": threshold,
            "threshold_ratio": threshold["cyclic"]/threshold["systematic"]}


def verify_cyclic_15():
    """Verify the compact shared-randomness (15,11) cyclic Hamming code with g(z)=1+z+z^4."""
    code = HammingRAC(4, cyclic_generator=GENERATOR_15)
    assert sorted(code.columns) == list(range(1, 16))
    supports = [set() for _ in range(code.n)]
    for j in range(code.m):
        output = GENERATOR_15 << j
        assert code.syndrome(output) == 0 and code.store(output) == (1 << j)
        for i in support(output):
            supports[i].add(j)
    assert all(s == set(code.addresses(i)) for i, s in enumerate(supports))
    widths = dict(sorted(Counter(len(code.addresses(i)) for i in range(code.n)).items()))
    assert widths == {1: 4, 2: 4, 3: 7}
    rng = Random(1511)
    for _ in range(1000):
        x = rng.getrandbits(code.n)
        err = [0] * code.n
        for seed in range(16):
            words = code.shared_codewords(x, seed)
            assert len(words) == 1
            message = code.store(words[0])
            for i in range(code.n):
                err[i] += int(code.read_shared(message, i, seed) != ((x >> i) & 1))
        assert all(e == 1 for e in err)
    p_sq = square_probability(15, 11)
    return {"n": 15, "m": 11, "generator_taps": list(support(GENERATOR_15)),
            "syndromes_checked": 15, "message_basis_vectors_checked": 11,
            "read_width_histogram": widths, "shared_success": "15/16",
            "p_avg_one_opt": pauli_weight_one_opt(15, 11), "p_square": p_sq,
            "shared_gain_over_weight_one": 15/16 - pauli_weight_one_opt(15, 11),
            "margin": 15/16 - p_sq}


def seven_bit_example():
    code = HammingRAC(3)
    word = 1 << 2
    outcomes = []
    for mask in code.corrections(code.syndrome(word)):
        corrected = word ^ mask
        message = code.store(corrected)
        outcomes.append({"flipped_labels": [i+1 for i in support(mask)],
                         "stored_bits": [(message >> i) & 1 for i in range(4)],
                         "answer_at_1": code.read(message, 0),
                         "answer_at_3": code.read(message, 2)})
    return outcomes


def antv_points():
    samples = [(16384, 0.6), (4096, 2/3), (2048, 0.7), (2048, 0.75),
               (1024, 0.8), (1024, 0.9)]
    rows = []
    for n, p in samples:
        m = math.ceil(n*(1-binary_entropy(p)) + 7*math.log2(n))
        p_square = square_probability(n, m)
        rows.append(dict(n=n, m=m, p=p, r=m/n, p_square=p_square, margin=p-p_square))
    return rows


def main():
    write_csv("antv_points.csv", antv_points())
    finite = []
    for k in range(2, 33):
        n = 2**k - 1
        m = n - k
        # Rationalized expression remains accurate close to unit fidelity.
        sq_error = k / (2*n*(1 + math.sqrt(m/n)))
        finite.append(dict(k=k, n=n, m=m, private_error=2/(n+1),
                           shared_error=1/(n+1), square_error=sq_error))
    write_csv("hamming.csv", finite)
    rates = []
    for j in range(501):
        r = j/500
        rates.append(dict(r=r, square_success=(1 + math.sqrt(r))/2,
                          entropy_success=1-inverse_entropy_lower(1-r)))
    write_csv("rate_limits.csv", rates)
    noise = []
    for j in range(321):
        eta = 10**(-7 + j/80)
        noise.append(dict(eta=eta, cyclic_p=bare_success(255/256, eta, 3),
                          systematic_p=bare_success(255/256, eta, 255),
                          square_p=square_probability(511, 502)))
    write_csv("readout_noise.csv", noise)
    verified = {"seven_bit_example": seven_bit_example(),
                "exhaustive": [exhaustive_errors(3, 1), exhaustive_errors(2, 2)],
                "weighted_distance": [verify_weighted_distance(k, copies)
                                      for k, copies in [(2, 2), (3, 1), (4, 1)]],
                "cyclic_code": verify_cyclic(), "cyclic_code_15": verify_cyclic_15(),
                "alpha_critical": 2*math.log(2)/(2*math.log(2)-1)}
    (HERE / "verification.json").write_text(json.dumps(verified, indent=2) + "\n", encoding="utf-8")
    print("Verified all inputs at (7,4) and (6,4), all 511 nonzero syndromes and all 502 basis vectors.")


if __name__ == "__main__":
    main()
