# Paper sources

This folder is the canonical source for all manuscripts written about this library. Edit manuscripts here, not in copies elsewhere.

## Files

| File | Content |
|---|---|
| `rstation-242-v2.md` | Manuscript, version 2 of rStation Collatz paper 242 (LaTeX math, no front matter). Relates the result to Armstrong's four-mismatch theorem and rStation 218 and adds the case of an odd number of V-blocks (Lean commit 7e7b5a8). |
| `rstation-242-v2-abstract.md` | Abstract for the metadata field of version 2 |
| `archive/rstation-242-v1-draft.md` | Last local draft before the v1 submission. The published v1 on rStation is authoritative. |

Published paper: https://rstation.ai/problems/collatz/papers/242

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
