module

public import CollatzLean.Equidistribution
public import CollatzLean.Primitive
public import CollatzLean.ReturnFormula
public import CollatzLean.TraceLattice

/-!
# Brücke zu rStation-Paper 245

Bindet die Lean-Entwicklung von rStation 245 („Collatz cycle numerators modulo a fixed
divisor“) als Abhängigkeit `CollatzLean` ein, festgehalten auf dem im Paper zitierten
Commit `e347290` von `konan108/collatz-numerator-equidistribution`.

Verfügbar sind unter anderem `Collatz.equidistribution`, `Collatz.equidistribution_prim`,
`Collatz.return_formula`, `Collatz.trace_lattice_count` und `Collatz.rotation_dvd_iff`.
Grundlage für den Forschungsauftrag `research/FORSCHUNGSAUFTRAG_WALK_MOD_P.md`.
-/

set_option linter.style.header false
