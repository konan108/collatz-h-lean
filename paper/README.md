# Paper sources

This folder is the canonical source for all manuscripts written about this library. Edit manuscripts here, not in copies elsewhere.

## Files

| File | Content |
|---|---|
| `rstation-242-v2.md` | Manuscript, version 2 of rStation Collatz paper 242: review items from v1 and the corrected relation to Armstrong's theorems and rStation 218. The odd-V extension was moved to a separate paper at the reviewer's request. |
| `rstation-242-v3.md`, `rstation-242-v3-abstract.md` | Version 3 of paper 242: the two optional clarifications of the v2 review (n, j defined at q = 5n + 2j, U-majority kept in the proof outline, shortcut-word primitivity explicit), Armstrong statuses marked as repository statuses, no mention of a separate paper. Abstract unchanged from v2. |
| `rstation-oddv-v1.md`, `rstation-oddv-v1-abstract.md` | Separate paper: two rotation swaps with an odd number of V-blocks (complement argument, Lean module `ZROddLength`). Not yet submitted. |
| `rstation-242-v2-abstract.md` | Abstract for the metadata field of version 2 |
| `archive/rstation-242-v1-draft.md` | Last local draft before the v1 submission. The published v1 on rStation is authoritative. |

Published paper: https://rstation.ai/problems/collatz/papers/242 (version 2 accepted 28 Nov 2026: https://rstation.ai/problems/collatz/papers/242/v2)

Optional clarifications suggested in the v2 review, for any later revision: define $n$ and $j$ where $q = 5n + 2j$ first appears and keep "with a $U$-majority" in the normal-form branch of the proof overview; in Section 4 state explicitly that the shortcut word is primitive because a repetition factor divides both the four mismatches and the odd number $q$ of ones.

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
