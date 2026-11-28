# Verification records

## Automatic check (every push)

The CI workflow (`.github/workflows/lean_action_ci.yml`) builds the library and then runs both axiom reports:

```
lake env lean Collatz/AxiomReport.lean
lake env lean Collatz/AxiomReportAP.lean
```

`skripte/check_axioms.py` fails the run if any reported theorem depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound` (in particular `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`), or if the reported theorem names (with multiplicity) differ from the `#print axioms` lines in the report file. Missing, unexpected and duplicate entries are listed. `skripte/test_check_axioms.py` runs as a regression test before every build. The raw output is attached to each run as the artifact `axiom-report-<commit>`, and a summary appears on the run page.

A green run on a commit therefore certifies: the full build succeeds, and every theorem in the axiom reports uses only the three standard axioms. External inputs (`EllisonBound`, `RhinBound`, `QuarterGap`, `StairQ`, …) appear only as visible hypotheses of type `Prop`.

## Records in this folder

| File | Content |
|---|---|
| `YYYY-MM-DD_HHMM.json` | Verification record for one package: new theorems with statements and hypotheses, build status, counts by hypothesis. Written as a delta to the previous record. |
| `axioms_ap_<commit>.txt` | Axiom report output kept for a specific commit (before the CI check existed). |

Records before 2026-11-28 15:45 are kept in the project notes, not here.

## Linking to a record

Use a raw link at a fixed commit, e.g.

```
https://raw.githubusercontent.com/konan108/collatz-h-lean/<commit>/verification/<file>
```
