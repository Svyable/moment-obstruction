/-!
# Trifference moment obstruction — Lean core (core-only Lean 4.36, no Mathlib)

ProofAtlas #399.  `T(n)` is the largest size of a ternary length-`n` code in
which every three distinct words have a coordinate displaying all three
symbols.  This file certifies, from first principles, the tractable core of
the moment-obstruction note (12 Dec 2026):

* `code31_trifferent` — an explicit 31-word length-10 code, checked by
  `decide` (all `C(31,3) = 4495` triples).  Provenance: the word list is
  from Agentic Information Theory, 7 Dec 2026 (`T10_31.txt`), unrefereed;
  what is certified here is the code itself, not its priority.
* `moment10` — if 40 heavy-counts `h` satisfy `Σh = 140` and
  `Σh(h-1) = 360` (the double counts forced by column profile `(13,13,14)`
  and pair matrix `((4,4,5),(4,4,5),(5,5,4))`), then every `h ∈ {3,4}` and
  exactly twenty of them equal `3` (hence twenty equal `4`).
* `moment11_contra` — 60 marked-counts `X ∈ {3,4,11}` cannot satisfy
  `ΣX = 220` and `ΣX(X-1) = 660`: the penalty sum would be `60`, but each
  penalty is `0` or `56`, so the sum is a multiple of `56`.
* Profile and shortening arithmetic: `(13,13,14)` / `(20,20,20)` are the
  only sorted column profiles; `T(11) ≤ 60` with `60` excluded gives
  `≤ 59`, and shortening `2m ≤ 3·59` gives `m ≤ 88`.

NOT certified here (written / external, stated exactly): the shortening
lemma `2T(n) ≤ 3T(n-1)` as a statement about codes, Kurz's enumeration
input `T(9) ≤ 27` and balancedness of 27-word length-9 shortenings, the
partner-mark argument forcing `X ∈ {3,4,11}`, and the C++ automorphism
searches.  So `T(11) ≤ 59` and `T(12) ≤ 88` are **conditional** on those
inputs; this file is the moment/counting core, not the whole proof, and
`T(10)` itself (31–40) is not determined.
-/

namespace TrifferenceMoment

/-! ## The explicit 31-word length-10 code -/

/-- Digit `i` of the base-3 encoding of a word. -/
def digit (w i : Nat) : Nat := (w / 3 ^ i) % 3

/-- Three words triffer if some coordinate shows all three symbols. -/
def triffers (a b c : Nat) : Bool :=
  (List.range 10).any fun i =>
    let x := digit a i
    let y := digit b i
    let z := digit c i
    x != y && y != z && x != z

/-- The 31 words, as base-3 integers (Agentic Information Theory, 7 Dec 2026). -/
def code31 : List Nat :=
  [0, 2257, 4067, 4424, 5692, 7038, 10312, 12047, 13725, 17449, 18401,
   21003, 21680, 22233, 25650, 27413, 28920, 32735, 33605, 35229, 38926,
   40405, 41241, 42471, 44466, 47434, 49394, 50424, 54571, 55747, 57111]

/-- Every triple of distinct positions triffers. -/
def checkCode (code : List Nat) : Bool :=
  (List.range code.length).all fun i =>
    (List.range code.length).all fun j =>
      (List.range code.length).all fun k =>
        !(i < j && j < k) ||
          triffers (code.getD i 0) (code.getD j 0) (code.getD k 0)

theorem code31_length : code31.length = 31 := by decide

theorem code31_nodup : code31.Nodup := by decide

theorem code31_bounded : ∀ w ∈ code31, w < 3 ^ 10 := by decide

/-- **Lower bound core:** the 31 words form a trifferent code, so the
    construction side of `31 ≤ T(10)` is kernel-checked. -/
theorem code31_trifferent : checkCode code31 = true := by decide

/-- Falsifier control: replacing one word by a duplicate breaks the check
    (a repeated word cannot triffer with itself and a third word). -/
theorem code31_mutant_rejected :
    checkCode (0 :: code31.tail) = true ∧ checkCode (1 :: code31.tail) = false := by
  decide

/-! ## The moment penalty -/

/-- Penalty `(h-3)(h-4)`: nonnegative on integers, zero exactly at `3, 4`. -/
def penalty (h : Int) : Int := (h - 3) * (h - 4)

theorem penalty_expand (h : Int) :
    penalty h = h * (h - 1) - 6 * h + 12 := by
  unfold penalty
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_one]
  omega

theorem penalty_nonneg (h : Int) : 0 ≤ penalty h := by
  unfold penalty
  by_cases hh : h ≤ 3
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact Int.mul_nonneg (by omega) (by omega)

theorem penalty_eq_zero {h : Int} (hh : penalty h = 0) : h = 3 ∨ h = 4 := by
  unfold penalty at hh
  rcases Int.mul_eq_zero.mp hh with h1 | h1
  · left; omega
  · right; omega

theorem penalty_eleven : penalty 11 = 56 := by decide

/-! ## Sums over a list of counts -/

def sumI : List Int → Int
  | [] => 0
  | h :: hs => h + sumI hs

def sumFact : List Int → Int
  | [] => 0
  | h :: hs => h * (h - 1) + sumFact hs

def sumPenalty : List Int → Int
  | [] => 0
  | h :: hs => penalty h + sumPenalty hs

/-- The moment identity: penalty sum is determined by the two double counts. -/
theorem sumPenalty_eq (hs : List Int) :
    sumPenalty hs = sumFact hs - 6 * sumI hs + 12 * (hs.length : Int) := by
  induction hs with
  | nil => decide
  | cons h hs ih =>
    simp only [sumPenalty, sumFact, sumI, List.length_cons]
    rw [penalty_expand, ih]
    omega

theorem sumPenalty_nonneg (hs : List Int) : 0 ≤ sumPenalty hs := by
  induction hs with
  | nil => decide
  | cons h hs ih =>
    simp only [sumPenalty]
    have := penalty_nonneg h
    omega

/-- If the penalty sum vanishes, every count is `3` or `4`. -/
theorem mem_three_or_four {hs : List Int} (hsum : sumPenalty hs = 0) :
    ∀ h ∈ hs, h = 3 ∨ h = 4 := by
  induction hs with
  | nil => intro h hh; cases hh
  | cons a hs ih =>
    intro h hh
    simp only [sumPenalty] at hsum
    have ha := penalty_nonneg a
    have hrest := sumPenalty_nonneg hs
    have ha0 : penalty a = 0 := by omega
    have hrest0 : sumPenalty hs = 0 := by omega
    cases hh with
    | head => exact penalty_eq_zero ha0
    | tail _ hh => exact ih hrest0 h hh

/-- Number of entries equal to `3`. -/
def countThree : List Int → Nat
  | [] => 0
  | h :: hs => (if h = 3 then 1 else 0) + countThree hs

/-- Invariant: entries in `{3,4}` satisfy `Σh + #(h=3) = 4 · length`. -/
theorem sum_add_countThree {hs : List Int}
    (hmem : ∀ h ∈ hs, h = 3 ∨ h = 4) :
    sumI hs + (countThree hs : Int) = 4 * (hs.length : Int) := by
  induction hs with
  | nil => decide
  | cons a hs ih =>
    have ha : a = 3 ∨ a = 4 := hmem a (by simp)
    have hmem' : ∀ h ∈ hs, h = 3 ∨ h = 4 :=
      fun h hh => hmem h (List.mem_cons_of_mem a hh)
    have ih' := ih hmem'
    simp only [List.length_cons, sumI, countThree]
    rcases ha with rfl | rfl
    · simp only [ite_true]; omega
    · simp only [show ¬ ((4 : Int) = 3) by decide, ite_false]; omega

/-- Entries in `{3,4}` with total `140` over `40` entries split `20 + 20`. -/
theorem countThree_eq_twenty {hs : List Int}
    (hmem : ∀ h ∈ hs, h = 3 ∨ h = 4)
    (hlen : hs.length = 40) (hsum : sumI hs = 140) :
    countThree hs = 20 := by
  have := sum_add_countThree hmem
  omega

/-! ## Length ten: the forced `20 + 20` split -/

/-- **Moment lemma (length 10).**  Forty heavy-counts with the forced
    double counts `Σh = 140`, `Σh(h-1) = 360` are twenty `3`s and
    twenty `4`s.  (The double counts themselves come from the written
    profile/pair-matrix argument; see file header.) -/
theorem moment10 {hs : List Int}
    (hlen : hs.length = 40) (h1 : sumI hs = 140) (h2 : sumFact hs = 360) :
    (∀ h ∈ hs, h = 3 ∨ h = 4) ∧ countThree hs = 20 := by
  have hpen : sumPenalty hs = 0 := by
    rw [sumPenalty_eq, h1, h2, hlen]; decide
  exact ⟨mem_three_or_four hpen,
    countThree_eq_twenty (mem_three_or_four hpen) hlen h1⟩

/-! ## Length eleven: the integrality gap -/

/-- Number of entries equal to `11`. -/
def countEleven : List Int → Nat
  | [] => 0
  | h :: hs => (if h = 11 then 1 else 0) + countEleven hs

/-- If every count is in `{3,4,11}`, the penalty sum is `56` times the
    number of `11`s. -/
theorem sumPenalty_of_mem {hs : List Int}
    (hmem : ∀ h ∈ hs, h = 3 ∨ h = 4 ∨ h = 11) :
    sumPenalty hs = 56 * (countEleven hs : Int) := by
  induction hs with
  | nil => decide
  | cons a hs ih =>
    have ha : a = 3 ∨ a = 4 ∨ a = 11 := hmem a (by simp)
    have hmem' : ∀ h ∈ hs, h = 3 ∨ h = 4 ∨ h = 11 :=
      fun h hh => hmem h (List.mem_cons_of_mem a hh)
    simp only [sumPenalty, countEleven]
    rw [ih hmem']
    rcases ha with rfl | rfl | rfl
    · simp only [show ¬ ((3 : Int) = 11) by decide, ite_false]
      have : penalty 3 = 0 := by decide
      omega
    · simp only [show ¬ ((4 : Int) = 11) by decide, ite_false]
      have : penalty 4 = 0 := by decide
      omega
    · simp only [ite_true]
      rw [penalty_eleven]
      omega

/-- **Moment obstruction (length 11).**  Sixty marked-counts in `{3,4,11}`
    cannot have the forced double counts `ΣX = 220`, `ΣX(X-1) = 660`:
    the penalty sum would have to be `60`, a non-multiple of `56`.
    (Forcing `X ∈ {3,4,11}` is the written partner-mark argument.) -/
theorem moment11_contra {hs : List Int}
    (hmem : ∀ h ∈ hs, h = 3 ∨ h = 4 ∨ h = 11)
    (hlen : hs.length = 60) (h1 : sumI hs = 220) (h2 : sumFact hs = 660) :
    False := by
  have hpen : sumPenalty hs = 60 := by
    rw [sumPenalty_eq, h1, h2, hlen]; decide
  rw [sumPenalty_of_mem hmem] at hpen
  omega

/-! ## Profiles and shortening arithmetic -/

/-- Sorted length-10 column profile: counts summing to `40` with every
    pair-sum `≤ 27` (each shortening has size `≤ T(9) ≤ 27`) force
    `(13,13,14)`. -/
theorem profile10 {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c)
    (hsum : a + b + c = 40)
    (h1 : a + b ≤ 27) (h2 : a + c ≤ 27) (h3 : b + c ≤ 27) :
    a = 13 ∧ b = 13 ∧ c = 14 := by omega

/-- Sorted length-11 column profile at size `60`: pair-sums `≤ 40`
    force `(20,20,20)`. -/
theorem profile11 {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c)
    (hsum : a + b + c = 60)
    (h1 : a + b ≤ 40) (h2 : a + c ≤ 40) (h3 : b + c ≤ 40) :
    a = 20 ∧ b = 20 ∧ c = 20 := by omega

/-- Pair matrix from the profile: light rows `(13,13,14) - (9,9,9)`,
    heavy row by column totals. -/
theorem pair_matrix :
    (13 - 9, 13 - 9, 14 - 9) = (4, 4, 5) ∧
    (13 - 4 - 4, 13 - 4 - 4, 14 - 5 - 5) = (5, 5, 4) := by decide

/-- Shortening arithmetic: `2m ≤ 3·27` gives `m ≤ 40` (length 10 from
    Kurz's `T(9) ≤ 27`); excluding `60` at length 11 gives `≤ 59`;
    `2m ≤ 3·59` gives `m ≤ 88` at length 12.  Boundary-sharp:
    `2·89 > 3·59`. -/
theorem shortening_arith :
    (∀ m : Nat, 2 * m ≤ 3 * 27 → m ≤ 40) ∧
    (∀ m : Nat, m ≤ 60 → m ≠ 60 → m ≤ 59) ∧
    (∀ m : Nat, 2 * m ≤ 3 * 59 → m ≤ 88) ∧
    2 * 89 > 3 * 59 := by
  refine ⟨fun m h => by omega, fun m h h' => by omega,
    fun m h => by omega, by decide⟩

/-- The double-count inputs, as arithmetic: `Σh = 10·14`,
    `Σh(h-1) = 10·9·4`, `ΣX = 11·20`, `ΣX(X-1) = 11·10·6`, and the
    resulting penalty sums `0` and `60`. -/
theorem double_counts :
    10 * 14 = 140 ∧ 10 * 9 * 4 = 360 ∧
    11 * 20 = 220 ∧ 11 * 10 * 6 = 660 ∧
    (360 : Int) - 6 * 140 + 12 * 40 = 0 ∧
    (660 : Int) - 6 * 220 + 12 * 60 = 60 := by decide

end TrifferenceMoment

#print axioms TrifferenceMoment.code31_trifferent
#print axioms TrifferenceMoment.moment10
#print axioms TrifferenceMoment.moment11_contra
#print axioms TrifferenceMoment.shortening_arith
