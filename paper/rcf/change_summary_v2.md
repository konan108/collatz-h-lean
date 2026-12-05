Revision v2 addressing the v1 review and adding formal verification of existing results (no new mathematical claims):

1. Related work: cited Paper 274 v1 (new reference [11]) in a new Remark 3.2 and in Section 7, distinguishing Theorem 3.1 (elementary forward floor without height threshold, exponent α^h) from the weighted, threshold-dependent propagation exponents of [11, Corollary 2C], which credit the earlier forum announcement.
2. Related work: acknowledged specifically that the run identities and an elementary backward height inequality are already in [2, Lemma 3] (Remark 3.2 and Section 7).
3. Section 5 renamed to "An Evertse route to bounding cycle length"; the closing paragraph of Section 4 now states that the criterion of Section 5 uses the whole cycle word, not the short window of Proposition 4.4.
4. Section 1: Conjecture 4.14 is described as the restricted residue-avoidance statement of [1], equivalent to convergence of H by [1, Proposition 4.15].
5. References renumbered in order of first citation ([11] Paper 274, [12] forum post 148 now first cited in Remark 3.2).
6. Formal verification (supporting evidence for existing claims): Propositions 5.2, 5.3 and 5.4(1) and the trace equation (5.1) are now formalized in Lean (`Collatz/EvertseRoute.lean`, CI run 47495352436, standard axioms only). Evertse's theorem enters as the explicit hypothesis `EvertsePos`, a consequence of (5.2) for positive lists; Proposition 5.3 uses the hypotheses `EvertseH` and `RhinBound`. Sections 1, 6, 8 and 9 describe this; the statements of the propositions are unchanged.
