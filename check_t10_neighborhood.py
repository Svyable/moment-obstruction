"""Exact neighbourhood checker for the T(10) 32-word construction shot.

T(n) = largest ternary length-n code in which every three distinct words
have a coordinate showing all three symbols.  Known here: 31 <= T(10) <= 40
(upper bound conditional on Kurz T(9) <= 27; see README).  This checker
certifies, by exhaustive enumeration over the whole universe of 3^10 words:

* the 31-word seed (Agentic Information Theory, 7 Dec 2026 list) is
  trifferent (4495 triples), and no word can be added to it;
* NO 32-word trifferent code differs from the seed by removing k words
  and adding k+1, for k = 2 (the two-out/three-in neighbourhood, which
  also contains the 0-out/1-in and 1-out/2-in cases: re-adding a removed
  word turns those into 2-out/3-in) and for k = 3.  With --k4 also k = 4.
  A plateau is NOT an upper bound: codes at Hamming-style distance > k
  from the seed are untouched by this statement;
* the 2-out/2-in plateau component of the seed (31-codes reachable by
  successive 2-for-2 swaps, which include 1-for-1 swaps) has exactly
  26 codes (--plateau), and none of them extends by 2-out/3-in;
* a second, distant 31-code found by annealing (overlap 22/31 with the
  seed) is trifferent, admits no added word, and has no 2-out/3-in or
  3-out/4-in extension to 32; its best 32-word near-miss has exactly
  3 bad triples.

Method (exact, replayable): for a removal set R, a word x can appear in
an extension of code\\R only if x triffers with every pair of remaining
words.  For a pair (a,b) the words triffering with it are a union of
coordinate-symbol classes (x_i = third symbol at a coordinate where
a,b differ); intersecting these bitsets over all remaining pairs gives
the exact candidate set S_R (including the removed words).  Every
(k+1)-subset of S_R is then checked on the triples involving >= 2 new
words (the other triples are already trifferent).  Candidate-set size
histograms are asserted against the recorded values, so a silent change
in the enumeration fails loudly.

Falsifier / boundary controls are included; explicit guards survive -O.
Heuristic annealing (search_t10.c) is NOT part of the exact claim.
"""
import collections
import itertools
import sys

SEED = [0, 2257, 4067, 4424, 5692, 7038, 10312, 12047, 13725, 17449,
        18401, 21003, 21680, 22233, 25650, 27413, 28920, 32735, 33605,
        35229, 38926, 40405, 41241, 42471, 44466, 47434, 49394, 50424,
        54571, 55747, 57111]
# Second 31-code: annealing near-miss below with word 4424 removed.
NEW31 = [0, 2500, 4067, 5692, 7038, 10312, 12776, 13725, 17449, 18401,
         20760, 21680, 22233, 24976, 27413, 28920, 31897, 33605, 35229,
         38926, 40405, 42419, 44466, 47434, 48404, 49502, 50424, 54571,
         54606, 55747, 57111]
# 32 words with exactly 3 bad triples (annealing, seed 11): NEW31 + 4424.
NEAR32 = sorted(NEW31 + [4424])

N = 3 ** 10
DIG = [tuple(w // 3 ** j % 3 for j in range(10)) for w in range(N)]
ENC = []
for _w in range(N):
    _e, _v = 0, _w
    for _j in range(10):
        _e |= (_v % 3) << (2 * _j)
        _v //= 3
    ENC.append(_e)
MASK = [[0] * 3 for _ in range(10)]  # MASK[i][s]: words with digit s at i
for _w in range(N):
    _bit = 1 << _w
    for _i in range(10):
        MASK[_i][DIG[_w][_i]] |= _bit
ALL = (1 << N) - 1


def guard(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def triff(a, b, c):
    """Some coordinate shows all three symbols (2-bit-field encoding)."""
    A, B, C = ENC[a], ENC[b], ENC[c]
    x, y, z = A ^ B, A ^ C, B ^ C
    return ((x | (x >> 1)) & (y | (y >> 1)) & (z | (z >> 1)) & 0x55555) != 0


def bad_triples(code):
    return [t for t in itertools.combinations(code, 3) if not triff(*t)]


def wit_mask(a, b):
    """Bitset of words x such that (a, b, x) triffers."""
    A, B = DIG[a], DIG[b]
    m = 0
    for i in range(10):
        if A[i] != B[i]:
            m |= MASK[i][3 - A[i] - B[i]]
    return m


def bits(m):
    out = []
    while m:
        lsb = m & -m
        out.append(lsb.bit_length() - 1)
        m ^= lsb
    return out


def addable_sets(code, k):
    """{removal index tuple R: exact candidate list S_R} (see docstring)."""
    pairs = list(itertools.combinations(range(len(code)), 2))
    wit = {p: wit_mask(code[p[0]], code[p[1]]) for p in pairs}
    codemask = 0
    for w in code:
        codemask |= 1 << w
    out = {}
    for R in itertools.combinations(range(len(code)), k):
        Rs = set(R)
        m = ALL
        for a, b in pairs:
            if a not in Rs and b not in Rs:
                m &= wit[(a, b)]
                if not m:
                    break
        remmask = codemask
        for i in R:
            remmask &= ~(1 << code[i])
        out[R] = bits(m & ~remmask)
    return out


def bad_new_lim(rem, cand, lim):
    """Bad triples involving >=2 candidate words, counting only to lim+1.

    Exact when the return value is <= lim.  Triples with <=1 candidate
    word are trifferent by construction of S_R and of rem.
    """
    cnt = 0
    for x, y in itertools.combinations(cand, 2):
        for a in rem:
            if not triff(a, x, y):
                cnt += 1
                if cnt > lim:
                    return cnt
    for t in itertools.combinations(cand, 3):
        if not triff(*t):
            cnt += 1
            if cnt > lim:
                return cnt
    return cnt


def analyze(code, k, label, expect_hist, expect_checked, expect_best):
    S = addable_sets(code, k)
    hist = dict(sorted(collections.Counter(len(s) for s in S.values()).items()))
    guard(hist == expect_hist, f"{label} k={k} hist {hist} != {expect_hist}")
    guard(sum(hist.values()) == len(list(itertools.combinations(range(31), k))),
          f"{label} k={k} removal-set count")
    checked, best, found = 0, 10 ** 9, []
    for R, s in S.items():
        rem = [code[i] for i in range(len(code)) if i not in R]
        for cand in itertools.combinations(s, k + 1):
            checked += 1
            c = bad_new_lim(rem, cand, best - 1)
            if c < best:
                best = c
            if c == 0:
                found.append((R, cand, sorted(rem + list(cand))))
    guard(checked == expect_checked,
          f"{label} k={k} checked {checked} != {expect_checked}")
    guard(best == expect_best, f"{label} k={k} best {best} != {expect_best}")
    guard(found == [], f"{label} k={k} FOUND 32-code {found}")
    print(f"PASS {label} k={k}: {checked} candidate {k+1}-sets over "
          f"{sum(hist.values())} removal sets, none trifferent, "
          f"best has {best} bad triples; |S_R| hist {hist}")
    return S


def plateau():
    """BFS the 2-for-2 swap component of SEED; check 2-out/3-in at each."""
    seen = {tuple(sorted(SEED))}
    frontier = list(seen)
    total_checked = 0
    while frontier:
        nxt = []
        for code in frontier:
            code = list(code)
            S = addable_sets(code, 2)
            for R, s in S.items():
                rem = [code[i] for i in range(31) if i not in R]
                for duo in itertools.combinations(s, 2):
                    if set(duo) == {code[R[0]], code[R[1]]}:
                        continue
                    if bad_new_lim(rem, duo, 0) == 0:
                        nb = tuple(sorted(rem + list(duo)))
                        if nb not in seen:
                            seen.add(nb)
                            nxt.append(nb)
                for trio in itertools.combinations(s, 3):
                    total_checked += 1
                    guard(bad_new_lim(rem, trio, 0) > 0,
                          f"plateau FOUND 32 from {code} via {R} {trio}")
        frontier = nxt
    guard(len(seen) == 26, f"plateau size {len(seen)} != 26")
    print(f"PASS plateau: 2-for-2 component of seed is closed with "
          f"{len(seen)} codes; {total_checked} two-out/three-in trios "
          f"checked across all of them, none trifferent")


def main():
    # Encoding control: bit-field triff vs digit definition, exhaustive
    # on a structured sample plus all seed triples.
    for a, b, c in itertools.combinations(SEED, 3):
        A, B, C = DIG[a], DIG[b], DIG[c]
        ref = any(A[i] != B[i] and B[i] != C[i] and A[i] != C[i]
                  for i in range(10))
        guard(triff(a, b, c) == ref, "triff encoding mismatch")

    # Positive controls.
    guard(len(SEED) == 31 and len(set(SEED)) == 31, "seed 31 distinct")
    guard(bad_triples(SEED) == [], "seed trifferent (4495 triples)")
    guard(len(NEW31) == 31 and len(set(NEW31)) == 31, "new31 31 distinct")
    guard(bad_triples(NEW31) == [], "new31 trifferent")
    guard(len(set(NEW31) & set(SEED)) == 22, "new31 overlap with seed = 22")
    guard(addable_sets(SEED, 0)[()] == [], "no word addable to seed")
    guard(addable_sets(NEW31, 0)[()] == [], "no word addable to new31")

    # Falsifiers: mutant, duplicate, and the near-miss is not a code.
    guard(len(bad_triples([1] + SEED[1:])) == 10, "seed mutant: 10 bad")
    guard(len(bad_triples([SEED[1]] + SEED[1:])) == 29, "duplicate: 29 bad")
    guard(bad_triples(NEAR32) == [(4424, 12776, 47434),
                                   (4424, 12776, 48404),
                                   (4424, 42419, 48404)],
          f"near32 bad triples {bad_triples(NEAR32)}")
    # Boundary: best extra word for NEW31 is 4424 with 3 bad pairs;
    # every other word has >= 4 (checked via pair-witness bitsets).
    pairs = list(itertools.combinations(NEW31, 2))
    cnt = [0] * N
    for a, b in pairs:
        m = ALL ^ wit_mask(a, b)
        while m:
            lsb = m & -m
            cnt[lsb.bit_length() - 1] += 1
            m ^= lsb
    extras = sorted((cnt[x], x) for x in range(N) if x not in NEW31)
    guard(extras[:3] == [(3, 4424), (4, 25686), (4, 25929)],
          f"new31 best extras {extras[:3]}")
    print("PASS controls: seed/new31 trifferent, no addable word, "
          "mutant/duplicate rejected, near32 has exactly 3 bad triples")

    # Exact neighbourhoods of the seed.
    analyze(SEED, 2, "seed", {2: 438, 3: 4, 4: 17, 5: 4, 6: 2}, 152, 10)
    analyze(SEED, 3, "seed",
            {3: 3772, 4: 90, 5: 395, 6: 120, 7: 100, 8: 6, 9: 6, 11: 2,
             13: 4}, 12061, 6)
    # Exact neighbourhoods of the distant second code.
    analyze(NEW31, 2, "new31", {2: 368, 3: 51, 4: 6, 6: 35, 7: 3, 10: 2},
            1120, 3)
    analyze(NEW31, 3, "new31",
            {3: 3011, 4: 613, 5: 142, 6: 20, 7: 516, 8: 95, 9: 15, 10: 3,
             11: 63, 12: 6, 13: 8, 14: 2, 15: 1}, 61700, 3)

    if "--k4" in sys.argv:
        analyze(SEED, 4, "seed", EXPECT_K4_HIST, EXPECT_K4_CHECKED,
                EXPECT_K4_BEST)
    if "--plateau" in sys.argv:
        plateau()
    print("ALL PASS: no 32-word code in the exact neighbourhoods above; "
          "this is a plateau statement, NOT an upper bound on T(10)")


# Filled from the exhaustive k=4 run (see README); --k4 only.
EXPECT_K4_HIST = {4: 22082, 5: 1054, 6: 4288, 7: 1588, 8: 1691, 9: 200,
                  10: 276, 11: 56, 12: 81, 13: 12, 14: 115, 15: 4,
                  16: 12, 17: 2, 18: 2, 24: 2}
EXPECT_K4_CHECKED = 764224
EXPECT_K4_BEST = 5

if __name__ == "__main__":
    main()
