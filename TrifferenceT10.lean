/-!
# Trifference T(10): second 31-code and a 3-bad-triple near-miss (Lean core)

Core-only Lean 4.36, no Mathlib.  `T(10)` is the largest size of a ternary
length-10 code in which every three distinct words have a coordinate
displaying all three symbols; `31 ≤ T(10) ≤ 40` (upper bound conditional
on Kurz's `T(9) ≤ 27`, see `TrifferenceMoment.lean` / README).

This file kernel-certifies, by `decide`, the explicit constructions from
the 32-word construction shot (13 Dec 2026):

* `new31_trifferent` — a second 31-word trifferent code, found by
  simulated annealing (`search_t10.c`, seed 11) as a 32-word set with
  exactly 3 bad triples, all containing the word `4424`; deleting `4424`
  gives this code.  It shares only 22 of 31 words with the seed code in
  `TrifferenceMoment.lean`, so it is not in the seed's 2-for-2 plateau
  component (which has exactly 26 codes; see
  `check_t10_neighborhood.py --plateau`).
* `near32_bad_count` — the 32-word near-miss `new31 ++ [4424]` has
  exactly 3 bad triples.  It is NOT a trifferent code and does NOT
  improve the lower bound: `T(10) ≥ 32` is not claimed.
* Falsifier controls: a one-word mutant of `new31` fails, and the
  near-miss fails the code check.

The exact neighbourhood exclusions (no 32-code within 2-out/3-in,
3-out/4-in, or 4-out/5-in of the seed; none within 2-out/3-in or
3-out/4-in of `new31`) are computational, certified by the replayable
checker `check_t10_neighborhood.py`, not by this Lean file.  A plateau
is not an upper bound on `T(10)`.
-/

namespace TrifferenceT10

/-- Digit `i` of the base-3 encoding of a word. -/
def digit (w i : Nat) : Nat := (w / 3 ^ i) % 3

/-- Three words triffer if some coordinate shows all three symbols. -/
def triffers (a b c : Nat) : Bool :=
  (List.range 10).any fun i =>
    let x := digit a i
    let y := digit b i
    let z := digit c i
    x != y && y != z && x != z

/-- Every triple of distinct positions triffers. -/
def checkCode (code : List Nat) : Bool :=
  (List.range code.length).all fun i =>
    (List.range code.length).all fun j =>
      (List.range code.length).all fun k =>
        !(i < j && j < k) ||
          triffers (code.getD i 0) (code.getD j 0) (code.getD k 0)

/-- Number of triples of distinct positions that do not triffer. -/
def countBad (code : List Nat) : Nat :=
  ((List.range code.length).map fun i =>
    ((List.range code.length).map fun j =>
      ((List.range code.length).map fun k =>
        if i < j && j < k &&
            !triffers (code.getD i 0) (code.getD j 0) (code.getD k 0)
        then 1 else 0).sum).sum).sum

/-- The second 31-word code (annealing near-miss minus `4424`). -/
def new31 : List Nat :=
  [0, 2500, 4067, 5692, 7038, 10312, 12776, 13725, 17449, 18401,
   20760, 21680, 22233, 24976, 27413, 28920, 31897, 33605, 35229,
   38926, 40405, 42419, 44466, 47434, 48404, 49502, 50424, 54571,
   54606, 55747, 57111]

/-- The 32-word near-miss: `new31` plus `4424`, exactly 3 bad triples. -/
def near32 : List Nat := new31 ++ [4424]

theorem new31_length : new31.length = 31 := by decide

theorem new31_nodup : new31.Nodup := by decide

theorem new31_bounded : ∀ w ∈ new31, w < 3 ^ 10 := by decide

/-- **Second construction:** `new31` is a trifferent code (all
    `C(31,3) = 4495` triples), kernel-checked.  Same bound as the seed,
    `31 ≤ T(10)`; no improvement claimed. -/
theorem new31_trifferent : checkCode new31 = true := by decide

/-- **Near-miss certificate:** the 32-word set has exactly 3 bad
    triples, so it is not a code and `T(10) ≥ 32` does not follow. -/
theorem near32_bad_count : countBad near32 = 3 := by decide

theorem near32_not_code : checkCode near32 = false := by decide

theorem near32_length : near32.length = 32 := by decide

/-- Falsifier control: replacing the first word of `new31` by `1`
    breaks the code check. -/
theorem new31_mutant_rejected : checkCode (1 :: new31.tail) = false := by
  decide

end TrifferenceT10

#print axioms TrifferenceT10.new31_trifferent
#print axioms TrifferenceT10.near32_bad_count
#print axioms TrifferenceT10.near32_not_code
