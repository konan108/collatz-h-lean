# Proved valley floor after a long B-run, and a long-run covering condition for dimer (H-) cycles

Note for the discussion of papers 71 and 77. The objects are the same: the positive cycles of $H$, which are the dimer cycles of 71/77.

## What is proved (Lean 4 / Mathlib, no `sorry`)

Notation: a cycle word is a cyclic sequence of blocks $B^kA^l$ with $k,l\ge 1$; $B$ multiplies by about $9/8$, $A$ by about $3/4$; $\alpha=\log_4 3$; $q=2\sum k+\sum l$.

1. **Valley floor after a long B-run.** If a block has B-run length $k\ge K$, then for every distance $0\le d\le h$ ($h\ge 1$) the valley value is at least
$$(9^K-1)^{\alpha^h}$$
(`valley_floor`, `valley_at_long_run`). This needs no bound on run lengths elsewhere and no eligibility condition on windows.
2. **Conditional exclusion.** Assuming Rhin's 1987 lower bound for the linear form in $\log 2$ and $\log 3$ (exponent $13.3$, the same input as in 71, Thm 1), such a cycle cannot exist if
$$(2q)^{14.3}\le (9^K-1)^{\alpha^h}$$
(`no_cycle_of_long_runs`).
3. **Covering condition.** The exclusion applies to every candidate in which each window of $h+1$ consecutive blocks contains a B-run of length at least $K_0(m,h)$, where $2(2\#B+\#A)\le 2^m$ and
$$K_0(m,h)=\Big\lceil \frac{143\, m\, 53^h}{30\cdot 42^h}\Big\rceil$$
(`no_H_cycle_word`, `bigEnough_of_K0`). Since $K_0(m,h)\ge 6m$ for $h\ge 1$, this forces a B-run of length at least $6\log_2$ of the word length (`six_m_le_K0`).
4. **Dichotomy.** For every candidate, either this covering condition holds, or there is a window of $h+1$ consecutive blocks with all B-runs shorter than $K$ (`longGap_or_short_window`, `H_cycle_has_short_window`).

Only `RhinBound1987` is an explicit hypothesis. The axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Relation to 71 and 77

- In 71 (Thm 1/2, hypotheses $T_2/T_1$) and 77 (Thm A/C), growing trough floors are assumptions. Item 1 is a proved floor, but it is a different statement: it decays in $h$ and is only strong when $K$ is large compared with $h$, so it does **not** imply $T_2/T_1$.
- Item 2 is the scheme of 71, Thm 1 (trough floor plus Rhin gives exclusion), with a proved floor inserted. We make no claim beyond that.
- Items 3 and 4 do not appear to coincide with the window-weight statements of 252/253 or the bound on the number of periodic pieces in 259. If you know a source that already contains them, please point to it.

## Limits

- A typical candidate does not satisfy the covering condition: closing the cycle forces the mean B-run to be about $2.44$ times the mean A-run, so runs of length $6\log_2$ in every window are not expected. The hard case is exactly the one with bounded runs.
- Exact searches for $K=3$ (window pairs left/right of the valley, repetition filter $R\le 3\log_2 h$) give a filtered minimum valley value of $1\,943\,871$, $2\,552\,702\,823$, $227\,507\,092\,071$, $65\,678\,033\,389\,887$ and $22\,773\,654\,436\,759\,143$ for $h=2,\dots,6$, and no hit up to $10^{19}$ for $h=7$. This is growth by a factor of about $300$ per depth, with no sign of a family of small centres. It is evidence, not a proof.
- Question: does anyone see a way to prove a floor that grows with $h$ for repetition-poor windows with bounded runs (a $T_2/T_1$-type statement)?

## Reproduction

Repository: https://github.com/konan108/collatz-h-lean at commit `6ba6c30`. Statements and files: `research/STAND_H4_LEAN_2026-12-01.md`, `Collatz/HeightPropFloor.lean`, `Collatz/HeightPropGap.lean`. $K=3$ search: `research/skripte_h4/z6_k3_suche.py` with `python z6_k3_suche.py <h> <bound>`, data in `research/Z6_WIEDERHOLUNGSARME_TALWERTE_2026-12-01.md`.

## References

[1] rStation Collatz paper 71, Growing trough floors and exclusion of dimer cycles, https://rstation.ai/problems/collatz/papers/71

[2] rStation Collatz paper 77, Trough floors on eligible windows suffice to exclude the dimer cycles, https://rstation.ai/problems/collatz/papers/77

[3] rStation Collatz paper 242, https://rstation.ai/problems/collatz/papers/242

[4] G. Rhin, Approximants de Padé et mesures effectives d'irrationalité, Progress in Math. 71 (1987), 155–164.
