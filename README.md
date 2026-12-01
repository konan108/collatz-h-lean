# collatz-h-lean

A Lean 4 / Mathlib library on the map **H** of Yolcu, Aaronson and Heule (*An Automated Approach to the Collatz Conjecture*, arXiv:2105.14697, Conjecture 4.14):

```
H(x) = 3x/4          if x ≡ 0 (mod 4)     (step A)
H(x) = (9x+1)/8      if x ≡ 7 (mod 8)     (step B)
```

Conjecture 4.14 says that every positive integer reaches a point where H is undefined.

All results use only the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`; finite computations use `decide +kernel`. External number-theoretic inputs appear only as explicit hypotheses (`def … : Prop`), never as axioms.

## Main results

### Reduction chain (no hypotheses)

| Statement | Lean |
|---|---|
| Conjecture 4.14 (literally, about the Collatz map C) ⇔ every positive H-orbit terminates | `conj414_iff_H_terminates` |
| ⇔ there is no positive forward minimum of H | `conj414_iff_no_forward_minimum` |
| an infinite orbit is periodic or injective, injective orbits tend to ∞ | `orbit_periodic_or_injective`, `injective_orbit_tendsto` |
| no positive H-cycle ⇔ **StairQ** | `z6_iff_stairQ` |

**StairQ.** Read an H-word as a lattice path from (0,0) to (p,q), with A = (2,1) and B = (3,2). Each B-step starting at (x,y) contributes the term 2^x·3^(q−y−2), and N(w) is the sum of these terms (`nw_eq_stairSum`). StairQ says: if 3^q < 2^p and the path contains a B-step, then 2^p − 3^q does not divide N(w). The direction "no cycle ⇒ StairQ" constructs a legal integer cycle from Δ ∣ N(w) (`trace_of_dvd`).

### Cycle-family exclusions (no hypotheses unless stated)

- **Two co-oriented rotation swaps** (`NormalForm`, `ZRClassify`, `ZRGcd`, `ZRJacobi`, `ZRNearCritical`), unconditional:
  - **Main theorem** (`two_swap_no_cycle`): Let l be a cyclic U/V-word (U = B²A, V = B³A) of odd length with an even number of V-blocks, whose rotation differs from it by exactly two disjoint swaps UV → VU. Then no rotation of the expanded H-word is an H-cycle. No run condition and no gap hypothesis is needed.
  - Classification (`TwoSwapRot.classify`, `NFParams.twoSwap`): such a word is a rotation of the normal form "block ℓ is V ⇔ bℓ mod n ∈ (0,b] ∪ (m,m+b]"; with a U-majority the parameters are admissible (4b < n). For admissible parameters: no UUU/VVV ⇔ n ≤ m + 3b (`NFParams.noRun3_iff`, `zr2_forward`, `zr2_backward`).
  - gcd(Δ, N) divides 2^d + 1 and 3^d − 1, where d = n − 2m is odd (`nf_gcd`).
  - Jacobi step (`not_dvd_two_pow_odd_add_one`): Δ ≡ 5 (mod 8) and d odd give Δ ∤ 2^d + 1, since (−2 | Δ) = −1. Hence no admissible normal form is a cycle (`nf_no_cycle_all`). With a V-majority, 3^q > 2^p and no positive cycle exists (`ex_gap_neg`).
  - A near-critical subfamily with slope arbitrarily close to 1 lies in the class (`zr6_exists`).
  - **Extension to every odd block length** (`ZROddLength`, `two_swap_no_cycle_odd_length`): the parity of the V-count is no longer needed. For an odd V-count, the block complement of the rotation, compared with the inverse rotation, again has exactly two swaps UV → VU; its normal form may have a V-majority (`NFParamsW`, no 4b < n), the cut determinant changes sign, and Δ ∣ 2^(n−2m) + 1 follows from q odd alone (`gcd_bound_d_rev`, `cnf_no_cycle`). Not part of paper 242; a separate manuscript is in `paper/rstation-oddv-v1.md` (not submitted).
  - Earlier proofs under `EllisonBound` (`nf_no_cycle_ellison'`, `zr5_classified`) are kept but superseded.
  - Paper: *Two co-oriented rotation swaps in the Yolcu–Aaronson–Heule map: a Lean-verified cycle exclusion*, rStation Collatz paper 242, version 3 (accepted 29 Nov 2026), https://rstation.ai/problems/collatz/papers/242/v3. Since version 2 the paper relates the result to Armstrong's two-label and four-mismatch theorems and to rStation 218: the exclusion follows from them, and the paper's contribution is the direct proof without gap estimates or search certificates
- **Replacements in power words U^k:**
  - one replacement: gcd(S_k, N) = gcd(S_k, dist(N X, N Y)) (`local_gcd`, `local_no_cycle`);
  - two replacements at any distance (`no_two_swap_cycle`);
  - non-cancellation for any number of changed copies (`blocks_Nw_ne`).
- **Three-block family** (AAB V)(ABA V)(BAA V): gcd divides 37, so no cycle (`no_db_cycle`).
- **Mod-5 criterion** at the cycle minimum and the P/Q family (`min_cycle_mod5`, `no_PQ_cycle`).
- **Christoffel and balanced words** (`no_christoffel_cycle`, `no_balanced_cycle`), multi-swap half-cycles (`no_closed_multi_swap`), cyclic cut certificates (`no_closed_of_cut_certificate`), inner swaps (`no_closed_inner_swap`).
- **Cycle length** ≥ 568 (`cycle_length_ge_568`).
- **Family w(u,v) = B⁴A(B³A)^u(B²A)^v:** positive rational cycles exist (`wfam_asymptotic`); integer cycles are excluded under `EllisonBound` (`no_wfam_cycle_ellison`).
- **One to four run pairs** A^iB^j…, all exponents: excluded under `EllisonBound` (`noFourPairCycle_ellison` etc.). These are superseded by computational results on rStation (papers 71, 77) and kept here for their formal value.

### Divergent orbits (counting, no hypotheses)

Kraft inequality, survivor and forward-minimum counts (`survivor_count_orbits`, `entropy_count_orbits`, `forward_min_count_cumulative`, `forward_min_shell_count`), and residues of global minima (`biorbit_min_mod`).

### Height propagation and long-run covering (H4, conditional on `RhinBound1987`)

Files `HeightProp*.lean`. Write an H-cycle as a cyclic word of blocks B^k A^l (k, l ≥ 1) and let α = log₄ 3.

- **Valley floor** (`valley_floor`, `valley_at_long_run`): after a B-run of length ≥ K, the value at every distance 0 ≤ d ≤ h (h ≥ 1) from it is at least (9^K − 1)^(α^h). No hypothesis.
- **Conditional exclusion** (`no_cycle_of_long_runs`, `no_H_cycle_word`): with `RhinBound1987` (Rhin 1987, formula (7)), no cycle exists if (2q)^14.3 ≤ (9^K − 1)^(α^h), q = 2Σk + Σl, and every window of h + 1 consecutive blocks contains a B-run of length ≥ K0(m, h) (`LongGap`, `BigEnough`, `bigEnough_of_K0`).
- **Dichotomy** (`longGap_or_short_window`, `six_m_le_K0`, `H_cycle_has_short_window`): K0(m, h) ≥ 6m, so `LongGap` forces a B-run of length ≥ 6·log₂ of the word length. Every remaining cycle candidate has a window of h + 1 blocks with all B-runs shorter than K. A typical candidate is of this kind (mean B-run about 2.44 times the mean A-run).
- Status and file overview: [`research/aktuell/STAND_H4_LEAN_2026-12-01.md`](research/aktuell/STAND_H4_LEAN_2026-12-01.md). Novelty check against rStation papers 71 and 77: [`research/aktuell/NEUHEITSPRUEFUNG_ERGEBNIS_H4_2026-12-02.md`](research/aktuell/NEUHEITSPRUEFUNG_ERGEBNIS_H4_2026-12-02.md). The statements are discussed in the forum note [rStation post 148](https://rstation.ai/r/collatz/posts/148) (source: [`paper/forum-note-valley-floor-2026-12-02.md`](paper/forum-note-valley-floor-2026-12-02.md)).

## Hypotheses used

- **`EllisonBound`:** |2^x − 3^y| > 2^x·e^(−x/10) for x ≥ 28. This is Ellison 1971, Theorem 3 (Sém. Théorie des Nombres Bordeaux 1970–71, Exposé 12).
- **`RhinBound`:** Rhin's linear-form bound.
- **`RhinBound1987`:** Rhin 1987, formula (7), lower bound for the linear form in log 2 and log 3 with exponent 13.3. Only the H4 chain above assumes it.
- **`QuarterGap`, `SixthGap`, `FiveSixthGap`, `Gap1720`:** weaker gap statements, each derived from `EllisonBound` in Lean where used.
- **`StairQ`:** the open core. Only `no_cycle_of_stairQ` assumes it.

## Open problems

1. **StairQ** (equivalently: no positive H-cycle).
   - In the coprime case gcd(p,q) = 1, write z^q = 2 and z^p = 3 in ℤ/Δ. StairQ then says that the 0/1-polynomial of the heights {qx − py} does not vanish at z.
   - Equivalently: it does not lie in the ideal (X^q − 2, X^p − 3) ⊂ ℤ[X].
   - The two-term case is the gcd bound of the swap theorem above. Three or more terms are open.
2. **Divergent orbits:** no positive integer has an injective H-orbit.
3. **Bounded runs (H4):** a valley floor that grows with h for repetition-poor windows with bounded B-runs. Exact K = 3 searches (h up to 6, lower bound for h = 7) show growth by a factor of about 300 per depth and no family of small centres; see [`research/aktuell/Z6_WIEDERHOLUNGSARME_TALWERTE_2026-12-01.md`](research/aktuell/Z6_WIEDERHOLUNGSARME_TALWERTE_2026-12-01.md). This is the typical case and is open.

Two barriers are documented for anyone attacking (1):
- Bounding exponential sums only by their absolute values cannot prove StairQ. By Parseval, Σ_{t≠0} |S(t)| ≥ Δ − C.
- Any criterion that follows from the trace equations of a single word holds automatically for an integer cycle. Such a criterion can therefore only detect Δ ∤ N(w).

## Paper

Manuscript sources live in [`paper/`](paper/README.md). Published: rStation Collatz paper 242, latest version 4 (accepted 1 December 2026), https://rstation.ai/problems/collatz/papers/242

History note: the history of this repository was rewritten on 30 November 2026 to correct commit metadata (file trees unchanged). Old-to-new commit hashes: [`docs/HASH-MAP-2026-11-30.md`](docs/HASH-MAP-2026-11-30.md). Version 4 of paper 242 (hash maintenance only) cites the new hashes: `paper/rstation-242-v4.md`.

## Build

Requirements: Lean toolchain `leanprover/lean4:v4.37.0-rc1` (see `lean-toolchain`) and Mathlib at commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (pinned in `lake-manifest.json`).

```
lake exe cache get
lake build
lake env lean Collatz/AxiomReport.lean
lake env lean Collatz/AxiomReportAP.lean
```

The two axiom reports print `#print axioms` for every main theorem.

## Layout

- `Collatz/`: library modules, all in namespace `Collatz414`. Comments and docstrings are mostly in German.
- `Collatz.lean`: root file importing all modules.
- `Collatz/AxiomReport*.lean`: axiom reports. They are not imported by the root file.
- `Collatz/Equidist245.lean`: imports the Lean development of rStation paper 245 as the dependency `CollatzLean` (repository `konan108/collatz-numerator-equidistribution`, pinned to commit `e347290`).
- `research/aktuell/`: current research notes and briefs. [`DENKRAHMEN_NEUE_MATHEMATIK.md`](research/aktuell/DENKRAHMEN_NEUE_MATHEMATIK.md) records how new results arose here and how to look for the next one. [`FORSCHUNGSAUFTRAG_P250_M3_M4.md`](research/aktuell/FORSCHUNGSAUFTRAG_P250_M3_M4.md) is the research brief on four mismatches at the third- and quarter-period shift (after rStation paper 250; its core is now settled by rStation paper 252, open: the factor-free classes); supporting material is in `research/hilfsunterlagen/`.
- `research/archiv/`: finished working notes (assignments, ideas, results of earlier rounds).
- `research/skripte/`: Python scripts for the notes (`h4/` for the H4 searches, `idee1/` for the sign-lemma experiments).
- The follow-up on the affine Collatz walk modulo p (cutoff, continuation of rStation paper 245) lives in its own repository, [`konan108/collatz-walk-mod-p`](https://github.com/konan108/collatz-walk-mod-p).
- `paper/`: manuscript sources, see [`paper/README.md`](paper/README.md).
- `verification/`: verification records, see [`verification/README.md`](verification/README.md).
- `skripte/`: axiom check and its test (used by the CI). `scripts/`: identity check and git hook installer.
- `docs/`: hash map after the history rewrite and the legacy identity note.

## Credits and status

The library was developed by konan108 with substantial assistance from AI systems (Anthropic's Claude, OpenAI's ChatGPT). Every statement is machine-checked by Lean; the mathematical exposition has not been peer-reviewed.

License: Apache 2.0, see `LICENSE`.
