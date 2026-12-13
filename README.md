# moment-obstruction

**Territory:** moment/integrality-gap obstructions for trifferent codes (ProofAtlas #399).

## Exact target
`T(n)` = largest ternary length-`n` code where every three distinct words have a coordinate showing all three symbols. Determine `T(10)` (currently `31<=T(10)<=40`), and make `T(11)<=59`, `T(12)<=88` unconditional.

## Status labels
- **PURE (Lean core here):** `TrifferenceMoment.lean` — explicit 31-word code by `decide` (4495 triples), `moment10` 20+20 heavy split, `moment11_contra` penalty 60 vs multiples of 56. Zero sorry, standard axioms.
- **PURE (Lean, T(10) shot):** `TrifferenceT10.lean` — a second 31-word code `new31` by `decide` (4495 triples; shares 22/31 words with the seed), and a 32-word near-miss `new31 ++ [4424]` with exactly 3 bad triples by `decide`. Axioms: `propext` only. The near-miss is **not** a code: `T(10)>=32` is not claimed.
- **Computational, exact (replayable checker):** `check_t10_neighborhood.py` — no 32-word trifferent code differs from the seed by k-out/(k+1)-in for k=2 (152 candidate trios over all 465 removal pairs, best 10 bad triples; this subsumes 0-out/1-in and 1-out/2-in), k=3 (12,061 candidate 4-sets, best 6 bad), or k=4 (`--k4`: 764,224 candidate 5-sets over 31,465 removal sets, best 5 bad). The seed's 2-for-2 plateau component is closed with exactly 26 codes (`--plateau`: 36,854 two-out/three-in trios across all of them, none works). `new31` likewise has no 2-out/3-in (1,120 trios, best 3 bad) or 3-out/4-in (61,700 4-sets, best 3 bad) extension, and neither 31-code admits any added word. **A plateau is not an upper bound:** 32-codes at distance >4 from the seed (and >3 from `new31`) are untouched.
- **Heuristic (no claim):** `search_t10.c` simulated annealing on 32-word sets, ~2.2M steps over completed runs (seeds 11/22 at 180s, 101/202/303 at 240s), best 3 bad triples; that set minus `4424` is `new31`. Finding nothing proves nothing.
- **Conditional/written:** `T(11)<=59`, `T(12)<=88` modulo Kurz inputs `T(9)=27` + balanced 27-codes (explicit hypotheses, never axioms). Candidate-novel mechanism, priority unaudited.
- **Open:** `T(10)` exact (32 not found, not excluded in general); asymmetric 40-word case; independent reproduction of Kurz seed enumeration (38,581+57 types).

## Smallest missing implication (T(10) construction side)
A 32-code, if one exists, is at swap-distance >=5 from the seed and >=4 from `new31`, or in a different basin entirely. The flip is either such a construction (then `T(10)>=32` by `decide` on the explicit list) or an upper-bound argument below 40 that does not route through the seed's neighbourhood.

## Next flip
Reproduce Kurz length-8 seed enumeration with replayable augmentation log, discharging the conditional inputs; or exclude asymmetric 40-codes via forced 20+20 split; or a 32-code outside the exact neighbourhoods above (annealing from new basins / larger exact swap radius).

## Prior art / credit
Kurz arXiv:2310.13563 exact values n<=9; 31-word list Agentic Information Theory Dec 7 2026, unrefereed, certified here as a code not priority; Bhandari–Khetan arXiv:2611.33212 asymptotic.
