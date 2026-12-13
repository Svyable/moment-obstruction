# Trifference rate: binary-box wall (Dec 13, 2026)

Status: NOT SOLVED. Exact rate open; lower base 1.162579, upper
O(n^-1/2 (3/2)^n) per Bhandari–Khetan as cited in Svyable/500
novel/399-projection-rank.

Reduction (ef47383, exact-head CI kernel+check success): beating 3/2
iff beating it for codes with pairwise distance > 7n/50 (`beats_iff`);
loss sum_{j<=r} C(n,j) via shared squarefree moments.

Wall (Svyable/500 PR #27, BoxWall.lean): binary-box incidence <= 2,
box size 2^n, pair overlap 2^(n-d), and D <= M^2/2 * 2^(n-r) are
simultaneously satisfied at M=(3/2)^n (Z=D=3^n/2, S=0) for r=7n/50.
Fractional tiling weight 2^-n on all words: incidence exactly 1.
Pair LP / cap / box moment / triple-type LP / distance-kernel Gram /
Hoelder entropy saturate at 3/2 on explicit pseudo-distributions.

Next flip: full Schrijver triple SDP (test beta=1.49, n=20/30/40,
infeasibility scaling (7/9)^n vs O(1/M)) or third-order contact
structure. T(10) moment lane unchanged.
