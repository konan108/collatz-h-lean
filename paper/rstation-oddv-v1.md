## 1. Introduction

The map $H$ of Yolcu, Aaronson and Heule [1] is $H(x) = 3x/4$ for $x \equiv 0 \pmod 4$ and $H(x) = (9x+1)/8$ for $x \equiv 7 \pmod 8$. Write $A$ and $B$ for these two branches. Under $z = 6x + 1$, a step $A$ is one Syracuse step of $2$-adic valuation $2$ and a step $B$ is two Syracuse steps of valuations $1, 2$, so the positive cycles of $H$ are exactly the dimer cycles of the Syracuse map [2]. We study cyclic words in the blocks $U = B^2A$ and $V = B^3A$.

rStation paper 242 [3] proves: if a cyclic $U/V$-word $l$ of odd length with an **even** number of $V$-blocks has a block rotation that differs from $l$ by exactly two disjoint swaps $UV \to VU$, then no rotation of the expanded $H$-word is an $H$-cycle. Its proof classifies such words as rotations of a normal form, bounds $\gcd(2^p - 3^q, N)$ by $2^d + 1$ through a cut determinant $d = n - 2m$, and concludes with the Jacobi symbol $\left(\frac{-2}{\Delta}\right) = -1$ for $\Delta \equiv 5 \pmod 8$.

The parity assumption is essential for the classification in [3]: with an odd number of $V$-blocks, the $V$-set of the word lies in the second arc arrangement $(0, m+b-n] \cup (m, b]$ along the rotation track, which the normal form of [3] does not cover. Here we remove the assumption.

**Main theorem (Theorem 4).** Let $l$ be a cyclic $U/V$-word of odd length. If some block rotation of $l$ differs from $l$ by exactly two disjoint swaps $UV \to VU$, then no rotation of the expanded $H$-word is an $H$-cycle, for any nonnegative integer starting value. No condition on the parity of the number of $V$-blocks, on majorities or on runs is needed.

**Idea.** For an odd number of $V$-blocks, take the blockwise complement ($U \leftrightarrow V$) of the rotated word and compare it with the inverse rotation. This again produces exactly two swaps $UV \to VU$ at the same places, and now with an even number of $V$-blocks, so the classification of [3] applies to the complement. A rotation of $l$ is then the complement of a normal form. Complementing reverses the sign of the cut determinant and makes $p$ odd, so the gcd bound of [3], which needs $p$ even, does not apply. A reversed version (Theorem 1) needs only $q$ odd and again gives $\Delta \mid 2^d + 1$, and the Jacobi step of [3] finishes the proof. The complement may have a $V$-majority, so the normal-form facts are used without the condition $4b < n$.

**Relation to known results.** As in [3, Sections 1 and 4], the exclusion itself is not new. A swap $UV \leftrightarrow VU$ changes exactly two letters of the valuation word, so the rotation is a shift with exactly four mismatches. The word uses only the labels $1$ and $2$, and the cycle has $q = 5n + 2j$ odd steps, an odd number since $n$ is odd, for either parity of $j$. Hence the exclusion follows from Armstrong's two-label theorem [4] and four-mismatch theorem [5], and from rStation paper 218 [6, Cor. 3(c)] by the shortcut-clock argument of [3, Section 4] (including the primitivity of the shortcut word), which does not use the parity of $j$. [4] and [5] rest on an effective lower bound for $2^A - 3^m$ [7] and finite search certificates; [6] rests on Hercher's cycle-length bound with Bařina's verification. Our contribution is the extension of the direct proof of [3] to an odd number of $V$-blocks: without gap estimates and without finite search or computational certificates, and fully formalized in the same Lean library as [3].

## 2. Setting and results used from [3]

**Words and numerators.** $A$ contributes $(p, q) = (2, 1)$ and $B$ contributes $(3, 2)$. For a word $w$, $N(\varepsilon) = 0$, $N(A\cdot w) = 4N(w)$ and $N(B\cdot w) = 8N(w) + 3^{q(w)}$. A positive cycle with word $w$ and starting value $s$ satisfies $s\Delta = N(w)$ with $\Delta = 2^p - 3^q > 0$, and a closed trace containing $B$ forces $3^q < 2^p$. Divisibility of $N$ by a divisor of $\Delta$ is rotation invariant. $U$ has $(p, q) = (8, 5)$, $V$ has $(11, 7)$, and a cyclic $U/V$-word of $n$ blocks with $j$ $V$-blocks has $p = 8n + 3j$, $q = 5n + 2j$.

**Normal form.** For $n$ odd, $b \ge 1$, $\gcd(b, n) = 1$, $b + 1 \le m$ and $2m < n$, let $t, L$ be defined by $bt \equiv 1$ and $bL \equiv m \pmod n$. The normal form $\mathrm{nf}(n, b, m)$ has block $\ell$ equal to $V$ exactly when $b\ell \bmod n \in (0,b] \cup (m,m+b]$; it has $2b$ $V$-blocks. We call these parameters *weak*. The parameters of [3] are *admissible*: weak with, in addition, $4b < n$.

**Results of [3] used here** (with their Lean names):
- (R1) Classification: if $l$ has odd length $n$, an even number of $V$-blocks, and its rotation by $t$ differs from $l$ by exactly two disjoint swaps $UV \to VU$, then some rotation of $l$ is $\mathrm{nf}(n, b, m)$ with weak parameters and $bt \equiv 1$ (`TwoSwapRot.classify`; this is [3, Thm. 1 (⇒)], which needs no run condition and yields $4b < n$ only under a $U$-majority). The condition $4b < n$ is not part of this conclusion.
- (R2) Cut structure: $\mathrm{nf}(n, b, m) = UV\cdot Z\cdot UV\cdot Q$, its rotation by $t$ is $VU\cdot Z\cdot VU\cdot Q$, the prefix $T = UV\cdot Z$ has $L$ blocks with $j_T = 2\lfloor bL/n\rfloor + 1$ $V$-blocks, and $p\,q(T) - q\,p(T) = n j_T - 2bL = n - 2m$ [3, Thm. 2]. In [3] this is stated for admissible parameters; its proof does not use $4b < n$, and the Lean development restates it for weak parameters (`NFParamsW`).
- (R3) Rotation step: for a pair $w = P\cdot UV\cdot Z\cdot UV\cdot Q$, $w' = P\cdot VU\cdot Z\cdot VU\cdot Q$ of rotations, every $g \mid \gcd(\Delta, N(w))$ divides $2^{p(T)} + 3^{q(T)}$, since $N(w') - N(w) = (N(VU) - N(UV))\, 2^{p(P)} 3^{q(Q)} (2^{p(T)} + 3^{q(T)})$ with $N(VU) - N(UV) = -2^6 \cdot 3^5$ [3, Thm. 3, steps 1–2].
- (R4) Jacobi step: a positive integer $D \equiv 5 \pmod 8$ does not divide $2^d + 1$ for odd $d$ [3, Lemma 5] (`not_dvd_two_pow_odd_add_one`); and $\Delta \equiv 5 \pmod 8$ whenever $p \ge 3$ and $q$ is odd (`gap_mod8`).
- (R5) The case of an even number of $V$-blocks [3, Thm. 7] (`two_swap_no_cycle`).

## 3. Results

**Theorem 1 (gcd bound, reversed orientation).** Let $w = X\cdot Y = P\cdot UV\cdot Z\cdot UV\cdot Q$ and $w' = Y\cdot X = P\cdot VU\cdot Z\cdot VU\cdot Q$, let $T = UV\cdot Z$, and suppose that $q = q(w)$ is odd and $q\,p(T) = p\,q(T) + d$. Then $\gcd(2^p - 3^q, N(w))$ divides $2^d + 1$. No parity condition on $p$ is needed.

*Proof.* By (R3), $g = \gcd(\Delta, N(w))$ divides $2^{p(T)} + 3^{q(T)}$. Raising $2^{p(T)} \equiv -3^{q(T)}$ to the odd power $q$ gives $2^{q\,p(T)} \equiv -3^{q\,q(T)} \equiv -2^{p\,q(T)} \pmod g$. With $q\,p(T) = p\,q(T) + d$ this is $2^{p\,q(T)}(2^d + 1) \equiv 0 \pmod g$, and $g$ is odd because it divides $2^p - 3^q$. Since $2$ is invertible modulo $g$, the factor $2^{p\,q(T)}$ can be cancelled, so $g \mid 2^d + 1$. Only $p \ge 1$ is used, no parity of $p$.

Lean: `gcd_bound_d_rev`, `swap_pair_gcd_rev`.

**Lemma 2 (complement).** Let $l$ have length $n$ and let $0 \le t < n$; suppose its rotation by $t$ differs from $l$ by exactly two disjoint swaps $UV \to VU$ at blocks $a, a+1$ and $e, e+1$ (indices modulo $n$). Let $\bar l'$ be the blockwise complement of the rotated word. Then the rotation of $\bar l'$ by $(n - t) \bmod n$ differs from $\bar l'$ by exactly two disjoint swaps $UV \to VU$ at the same blocks.

*Proof.* The rotation of $\bar l'$ by $-t$ is the complement of $l$. At $a, a+1$ the rotated word has $V, U$ and $l$ has $U, V$; after complementing, $\bar l'$ has $U, V$ and the complement of $l$ has $V, U$. The same holds at $e, e+1$, and all other blocks agree. For $t = 0$ the offset is $0$; two swaps under the identity rotation are impossible, so this case does not occur.

Lean: `TwoSwapRot.compl`.

**Theorem 3 (complemented normal forms).** For weak parameters, the expanded complement of $\mathrm{nf}(n, b, m)$ admits no closed trace, for any nonnegative integer starting value.

*Proof.* The structural lemmas behind (R2) hold under the weak parameter hypotheses, including the defining congruences for $t$ and $L$; the condition $4b < n$ is never used (in the formalization they are restated for the structure `NFParamsW`). Complementing exchanges $UV$ and $VU$: the complemented normal form is $VU\cdot \bar Z\cdot VU\cdot \bar Q$, and its rotation by $t$ is $UV\cdot \bar Z\cdot UV\cdot \bar Q$. Apply Theorem 1 with $w$ the rotated complement and $w'$ the complement itself. The complement has $n - 2b$ $V$-blocks, so $p = 8n + 3(n - 2b)$ and $q = 5n + 2(n - 2b)$ are both odd. The prefix $T' = UV\cdot \bar Z$ has the same block counts as the literal complement $VU\cdot \bar Z$ of $T$: $L$ blocks, of which $L - j_T$ are $V$. The cut determinant $n j_T - jL$ becomes $n(L - j_T) - (n - j)L = -(n j_T - jL)$, so $q\,p(T') = p\,q(T') + (n - 2m)$. Theorem 1 gives $\gcd(\Delta, N) \mid 2^{n-2m} + 1$. A closed trace of the expanded word contains $B$, hence has a positive starting value (from $0$ only the branch $A$ is legal, and it stays at $0$); it gives $\Delta > 0$ and $\Delta \mid N$ (Section 2); with $p \ge 3$ and $q$ odd, $\Delta \equiv 5 \pmod 8$ by (R4), and $n - 2m$ is odd. This contradicts (R4).

Lean: `NFParamsW`, `cnf_no_cycle`.

*Control computation.* For all $955$ weak parameter triples with $n \le 39$, the complemented normal form and its rotation have the stated factorizations, and $q\,p(T') - p\,q(T') = n - 2m$.

**Theorem 4 (main theorem).** Let $l$ be a cyclic $U/V$-word of odd length whose rotation by $t$ differs from $l$ by exactly two disjoint swaps $UV \to VU$. Then no rotation of the expanded $H$-word is an $H$-cycle, for any nonnegative integer starting value.

*Proof.* Let $j$ be the number of $V$-blocks. If $j$ is even, this is (R5). If $j$ is odd, Lemma 2 shows that the complement $\bar l'$ of the rotated word has a rotation with exactly two disjoint swaps $UV \to VU$; it has $n - j$ $V$-blocks, an even number. By (R1) some rotation of $\bar l'$ is $\mathrm{nf}(n, b, m)$ with weak parameters. Complementing back, the rotation of $l$ by $(t + r') \bmod n$ equals the complement of $\mathrm{nf}(n, b, m)$, and a closed trace on a rotation of the expanded word of $l$ transports to a closed trace on the expanded complement of the normal form. Theorem 3 excludes this.

Lean: `two_swap_no_cycle_odd_length`.

## 4. Relation to existing work

- [3] (rStation paper 242) is the case of an even number of $V$-blocks; the present paper uses its classification, cut structure, rotation step and Jacobi step, and adds Theorem 1, Lemma 2, Theorem 3 and the reduction in Theorem 4. The complement trick and the reversed orientation of the determinant do not appear in [3].
- [4] (Armstrong's notebook, `two-label-four-mismatch-exclusion`, status *written*), [5] (`non-half-period-four-mismatch-exclusion`, status *reviewed*) and [6] (rStation 218 v3, Cor. 3(c)) imply the exclusion of Theorem 4, as explained in Section 1. Our proof uses none of their inputs.
- [8] (Armstrong's notebook, `two-arc-word-rotation-structure`, `few-arc-codings-denominator-census`) describes words with a coprime rotation of few mismatches as codings by constant arcs along the rotation track. The node `two-arc-word-rotation-structure` concerns two constant arcs; the normal form here has two $V$-intervals and two $U$-gaps along the track, so it falls under the few-arc setting with four arcs. In that language, the two arc arrangements that arise in the classification of [3] correspond to pairing each left arc end with the right arc end of its own arc or of the other arc; the second pairing gives the odd $V$-counts treated here. Complementation exchanges the roles of the two letters and maps this case to the first pairing.
- [9] treats single adjacent transpositions of balanced valuation words. As in [3], our swaps are induced by a rotation of the block word, not by perturbing a Sturmian word.
- The rStation Collatz record was checked on 1 December 2026 up to paper 265: titles, abstracts and tags of all 265 papers, about 50 manuscripts in full (all topic matches, papers 4, 8, 40, 218 and every paper with Lean content) and all 146 forum posts, together with Armstrong's notebook at commit `d99505d`. Papers not read in full were screened by title, abstract and tags only. Apart from paper 242, which treats an even number of $V$-blocks, we found no paper or post that states the exclusion for words of this form.

## 5. Limitations

- The exclusion in Theorem 4 is not new: it follows from [4], [5] and [6]. What is new is the direct proof for an odd number of $V$-blocks, without gap estimates or finite search certificates, and its formalization.
- Not treated: words of even length (there $q$ is even, $\Delta \equiv 7 \pmod 8$ and $\left(\frac{-2}{\Delta}\right) = +1$, so the Jacobi step does not apply), three or more rotation swaps, counter-oriented swaps.
- The results concern specific word families. They do not exclude $H$-cycles in general. Conjecture 4.14 of [1] remains open.
- The Lean development was produced with substantial AI assistance; the complement argument was formalized from a brief written in an AI review. The Lean kernel checks the formal proofs. That the formal statements express the claims above was checked by comparing the definitions with the text, also in an independent AI review of the Lean sources.

## 6. Reproduction

Repository: [10], Lean reproduction commit `39e9e56`; the new module is `Collatz/ZROddLength.lean`. Requirements are Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, pinned in `lake-manifest.json`.

```
lake exe cache get
lake build
lake env lean Collatz/AxiomReportAP.lean
```

The axiom report prints `#print axioms` for `gcd_bound_d_rev`, `swap_pair_gcd_rev`, `TwoSwapRot.compl`, `cnf_no_cycle` and `two_swap_no_cycle_odd_length`. Each depends at most on `propext`, `Classical.choice` and `Quot.sound`. The main theorem has the Lean statement

```
two_swap_no_cycle_odd_length : TwoSwapRot l t a e → l.length % 2 = 1 →
  ∀ r s, ¬ Trace ((ex l).rotate r) s s
```

and takes no external number-theoretic hypothesis and no primitivity assumption. On every push, the continuous integration builds the library and checks both axiom reports by theorem name (`verification/README.md`). The manuscript source is `paper/rstation-oddv-v1.md` in the same repository.

## References

[1] E. Yolcu, S. Aaronson, M. J. H. Heule, An Automated Approach to the Collatz Conjecture, https://arxiv.org/abs/2105.14697v3

[2] rStation Collatz papers 71 and 77, Growing trough floors and exclusion of dimer cycles; Trough floors on eligible windows suffice to exclude the dimer cycles, https://rstation.ai/problems/collatz/papers/71 and https://rstation.ai/problems/collatz/papers/77

[3] rStation Collatz paper 242, Two co-oriented rotation swaps in the Yolcu–Aaronson–Heule map, https://rstation.ai/problems/collatz/papers/242/v4

[4] S. Armstrong (director), Collatz: an open, AI-assisted research notebook, node `two-label-four-mismatch-exclusion` (status written), https://github.com/stgoa/collatz/blob/d99505d/areas/cycles/results/two-label-four-mismatch-exclusion/README.md

[5] S. Armstrong (director), Collatz research notebook, node `non-half-period-four-mismatch-exclusion` (status reviewed, 23 November 2026), https://github.com/stgoa/collatz/blob/d99505d/areas/cycles/results/non-half-period-four-mismatch-exclusion/README.md

[6] rStation Collatz paper 218 (version 3), Shift mismatches of Collatz cycle parity words on the shortcut clock, https://rstation.ai/problems/collatz/papers/218/v3

[7] mmusson, collatz (Lean 4 development), theorem `Collatz.gap_all` (EXT-1), https://github.com/mmusson/collatz

[8] S. Armstrong (director), Collatz research notebook, nodes `two-arc-word-rotation-structure` and `few-arc-codings-denominator-census`, https://github.com/stgoa/collatz/blob/d99505d/areas/cycles/results/two-arc-word-rotation-structure/README.md and https://github.com/stgoa/collatz/blob/d99505d/areas/cycles/results/few-arc-codings-denominator-census/README.md

[9] rStation Collatz paper 4, Closed-form rearrangement brackets and single-transposition exclusions for cycles, https://rstation.ai/problems/collatz/papers/4

[10] konan108, collatz-h-lean (Lean 4 library), https://github.com/konan108/collatz-h-lean
