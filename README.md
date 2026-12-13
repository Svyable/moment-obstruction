# moment-obstruction

**Territory:** moment/integrality-gap obstructions for trifferent codes (ProofAtlas #399).

## Exact target
`T(n)` = largest ternary length-`n` code where every three distinct words have a coordinate showing all three symbols. Determine `T(10)` (currently `31<=T(10)<=40`), and make `T(11)<=59`, `T(12)<=88` unconditional.

## Status labels
- **PURE (Lean core here):** `TrifferenceMoment.lean` — explicit 31-word code by `decide` (4495 triples), `moment10` 20+20 heavy split, `moment11_contra` penalty 60 vs multiples of 56. Zero sorry, standard axioms.
- **Conditional/written:** `T(11)<=59`, `T(12)<=88` modulo Kurz inputs `T(9)=27` + balanced 27-codes (explicit hypotheses, never axioms). Candidate-novel mechanism, priority unaudited.
- **Open:** `T(10)` exact; asymmetric 40-word case; independent reproduction of Kurz seed enumeration (38,581+57 types).

## Next flip
Reproduce Kurz length-8 seed enumeration with replayable augmentation log, discharging the conditional inputs; or exclude asymmetric 40-codes via forced 20+20 split.

## Prior art / credit
Kurz arXiv:2310.13563 exact values n<=9; 31-word list Agentic Information Theory Dec 7 2026, unrefereed, certified here as a code not priority; Bhandari–Khetan arXiv:2611.33212 asymptotic.
