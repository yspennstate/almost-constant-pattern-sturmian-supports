# Almost Constant Pattern Sturmian Sequences: Arbitrarily Slow Sublinear Support Decay and Fixed-Step Arithmetic Progression Rigidity

Yitzchak Shmalo, Einstein Institute of Mathematics and the Rachel and Selim Benin School of Computer Science and Engineering, The Hebrew University of Jerusalem.

Paper: [main.pdf](main.pdf) (source: [main.tex](main.tex)). Zenodo: [10.5281/zenodo.25497748](https://doi.org/10.5281/zenodo.25497748)

## Abstract

Le, Pavlov, and Schlortt asked whether almost constant pattern Sturmian sequences satisfy stronger smallness conditions than zero upper Banach density. We settle this question in two complementary directions. First, no stronger uniform window-count decay holds: for every function φ: N → (0,∞) with φ(L)/L → 0, there exists an infinite support S ⊂ N_0 with d*(S) = 0 whose indicator sequence x = 1_S is pattern Sturmian (p*_x(n) = 2n for all n ≥ 1) yet satisfies limsup_{L→∞} |S ∩ [0,L)|/φ(L) = ∞, containing arbitrarily long finite arithmetic progressions. Explicitly, adjoining d_j-term progressions d_j − 1 + k d_j (d_1 = 2, d_{j+1} = 2 d_j^2) gives M_S(L) = Θ(√L) along L = d_j^2 and M_S(L) ≤ (7/3)√L + 2 globally. Second, we prove a positive rigidity obstruction: for every fixed step d ≥ 1, all non-initial maximal step-d arithmetic progressions in any almost constant pattern Sturmian support take at most two consecutive lengths {L_d, L_d + 1}.

## Files

- `main.tex`, `main.pdf`: the paper (build with pdflatex).
- `code/verify_pattern_sturmian.py`
- `code/verify_pattern_sturmian.log`

## Code

With Python 3 (standard library only), run `python code/verify_pattern_sturmian.py`; its output is in `code/verify_pattern_sturmian.log` and ends with ALL_VERIFICATIONS_PASS.
