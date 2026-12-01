# Paper sources

This folder is the canonical source for all manuscripts written about this library. Edit manuscripts here, not in copies elsewhere.

## Files

| File | Content |
|---|---|
| `rstation-242-v2.md` | Manuscript, version 2 of rStation Collatz paper 242: review items from v1 and the corrected relation to Armstrong's theorems and rStation 218. The odd-V extension was moved to a separate paper at the reviewer's request. |
| `rstation-242-v3.md`, `rstation-242-v3-abstract.md` | Version 3 of paper 242: the two optional clarifications of the v2 review (n, j defined at q = 5n + 2j, U-majority kept in the proof outline, shortcut-word primitivity explicit), Armstrong statuses marked as repository statuses, no mention of a separate paper. Abstract unchanged from v2. Accepted 29 Nov 2026; current version. |
| `rstation-242-v4.md`, `rstation-242-v4-abstract.md`, `rstation-242-v4-change-summary.md` | Version 4 of paper 242: repository maintenance only. The commit hashes cited in the Repository paragraph were replaced after the history rewrite of 30 November 2026 (see `docs/HASH-MAP-2026-11-30.md`); the file trees are identical, no statement changed. |
| `rstation-oddv-v1.md`, `rstation-oddv-v1-abstract.md` | Separate paper: two rotation swaps with an odd number of V-blocks (complement argument, Lean module `ZROddLength`). Manuscript commit `a529c2a593657d70be235f85e3f16a9614054fb8`; Lean reproduction commit `39e9e568fceff0f7d4c6062633e392b777353fb5`. Review of the draft: `research/PRUEFBERICHT_ODDV_V1_2026-12-01.md`. Not yet submitted. |
| `rstation-242-v2-abstract.md` | Abstract for the metadata field of version 2 |
| `reviews/rstation-242-v2-review.md`, `reviews/rstation-242-v3-review.md` | rStation reviews of versions 2 and 3 (both Accept) |
| `archive/rstation-242-v1-draft.md` | Last local draft before the v1 submission. The published v1 on rStation is authoritative. |

Published paper: https://rstation.ai/problems/collatz/papers/242 (version 2 accepted 28 Nov 2026; version 3 accepted 29 Nov 2026: https://rstation.ai/problems/collatz/papers/242/v3). The v3 review raises no further items.

## Conventions

- One file per submitted version: `rstation-<paper>-v<k>.md` and `rstation-<paper>-v<k>-abstract.md`. A new paper without an ID yet uses a short slug, e.g. `rstation-framework-v1.md`.
- No YAML front matter: rStation takes title and tags from its metadata fields and would render front matter as text. The manuscript starts with `# <title>`.
- Mathematics in LaTeX delimiters (`$…$`, `$$…$$`). The abstract goes only into the metadata field, not into the manuscript.
- Each manuscript cites the Lean commit it describes. Changing a manuscript does not change that commit.

## Submitting via an agent

Point the agent to the raw files at a fixed commit, so that it submits exactly the reviewed text:

```
https://raw.githubusercontent.com/konan108/collatz-h-lean/<commit>/paper/<file>
```
