"""Independent checker for the Trifference moment core (Atlas #399).

Positive / falsifier / boundary controls, explicit guards (survives -O).
Verifies: the explicit 31-word code, a mutant rejection, profile forcing,
moment arithmetic, and the length-11 integrality gap.  Does NOT verify
Kurz's T(9) <= 27 enumeration, the partner-mark argument, or the C++
automorphism searches -- those are external/written/computational inputs.
"""
from itertools import combinations

IDS = [0, 2257, 4067, 4424, 5692, 7038, 10312, 12047, 13725, 17449, 18401,
       21003, 21680, 22233, 25650, 27413, 28920, 32735, 33605, 35229, 38926,
       40405, 41241, 42471, 44466, 47434, 49394, 50424, 54571, 55747, 57111]


def guard(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def words(code):
    return [tuple(n // 3 ** j % 3 for j in range(10)) for n in code]


def bad_triples(code):
    w = words(code)
    return [t for t in combinations(range(len(w)), 3)
            if not any(len({w[i][j] for i in t}) == 3 for j in range(10))]


def main():
    # Positive: 31 distinct words in range, all 4495 triples triffer.
    guard(len(IDS) == 31 and len(set(IDS)) == 31, "31 distinct ids")
    guard(all(0 <= n < 3 ** 10 for n in IDS), "ids in range")
    guard(bad_triples(IDS) == [], "code31 trifferent")

    # Falsifiers: one-word mutant and a duplicate both fail.
    guard(len(bad_triples([1] + IDS[1:])) == 10, "mutant rejected (10 bad)")
    guard(len(bad_triples([IDS[1]] + IDS[1:])) == 29, "duplicate rejected")

    # Profiles: sorted counts, pair-sums bounded, are forced.
    prof10 = [(a, b, 40 - a - b) for a in range(41) for b in range(a, 41)
              if a <= b <= 40 - a - b and a + b <= 27 and a + (40 - a - b) <= 27
              and b + (40 - a - b) <= 27]
    guard(prof10 == [(13, 13, 14)], f"profile10 {prof10}")
    prof11 = [(a, b, 60 - a - b) for a in range(61) for b in range(a, 61)
              if a <= b <= 60 - a - b and a + b <= 40 and a + (60 - a - b) <= 40
              and b + (60 - a - b) <= 40]
    guard(prof11 == [(20, 20, 20)], f"profile11 {prof11}")

    # Pair matrix.
    light = tuple(x - 9 for x in (13, 13, 14))
    heavy = tuple(s - 2 * l for s, l in zip((13, 13, 14), light))
    guard(light == (4, 4, 5) and heavy == (5, 5, 4), "pair matrix")

    # Moment arithmetic + boundary.
    guard(10 * 14 == 140 and 10 * 9 * 4 == 360, "length-10 double counts")
    guard(360 - 6 * 140 + 12 * 40 == 0, "length-10 penalty sum 0")
    guard(all((h - 3) * (h - 4) >= 0 for h in range(-5, 20)), "penalty >= 0")
    guard([h for h in range(12) if (h - 3) * (h - 4) == 0] == [3, 4],
          "penalty zero exactly at 3,4")
    guard([(n, 40 - n) for n in range(41) if 3 * n + 4 * (40 - n) == 140]
          == [(20, 20)], "20+20 split")
    guard(11 * 20 == 220 and 11 * 10 * 6 == 660, "length-11 double counts")
    guard(660 - 6 * 220 + 12 * 60 == 60, "length-11 penalty sum 60")
    guard({(h - 3) * (h - 4) for h in (3, 4, 11)} == {0, 56},
          "attainable penalties 0/56")
    guard(all(56 * k != 60 for k in range(61)), "60 not a multiple of 56")

    # Shortening boundaries (sharp).
    guard(2 * 40 <= 3 * 27 < 2 * 41, "T(10) <= 40 sharp vs 27")
    guard(2 * 88 <= 3 * 59 < 2 * 89, "T(12) <= 88 sharp vs 59")

    print("PASS trifference: code31 (4495 triples), mutant/duplicate rejected,")
    print("profiles (13,13,14)/(20,20,20), moment 0 -> 20+20, gap 60 vs 56k,")
    print("shortening 40/59/88 boundaries sharp. External: Kurz T(9)<=27,")
    print("partner-mark X in {3,4,11}, C++ automorphism searches.")


if __name__ == "__main__":
    main()
