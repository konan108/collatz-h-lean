module

public import Collatz.CycleEquation

set_option linter.style.header false

/-!
# Drei-Block-Satz: w = (AAB V)(ABA V)(BAA V)

Für ein beliebiges H-Wort V (auch leer) seien U₀ = AAB·V, U₁ = ABA·V, U₂ = BAA·V und
w = U₀ U₁ U₂. Alle drei Blöcke haben dieselben Exponenten; M = 3^(4 + q(V)),
D = 2^(7 + p(V)) und S = M² + M·D + D².

* DB-1 `db_gcd`: Nat.gcd S (N(w)) ∣ 37 für jedes V (ohne Zyklusannahme).
  Weg: N(w) + h·D·(4M + 7D) = (16h + 128·N(V))·S mit h = 3^q(V); S ist ungerade und nicht
  durch 3 teilbar; 16S + 3D(4M + 7D) = (4M + 7D)·4M + 37D².
* DB-2 `no_db_cycle`: Keine Rotation von w hat einen geschlossenen Trace (für jeden Startwert).
  Weg: 2^p(w) − 3^q(w) = D³ − M³ = (D − M)·S, also S ∣ N(w); mit DB-1 S ∣ 37, aber S > 37.

Ohne EllisonBound und RhinBound.
-/

@[expose] public section

namespace Collatz414

/-- w = (AAB V)(ABA V)(BAA V). -/
def dbWord (V : List Bool) : List Bool :=
  ([true, true, false] ++ V) ++ ([true, false, true] ++ V) ++ ([false, true, true] ++ V)

/-- Blocksteigung, Dreierteil: M = 3^(4 + q(V)). -/
def dbM (V : List Bool) : ℕ := 3 ^ (4 + qExp V)

/-- Blocksteigung, Zweierteil: D = 2^(7 + p(V)). -/
def dbD (V : List Bool) : ℕ := 2 ^ (7 + pExp V)

/-- S = M² + M·D + D². -/
def dbS (V : List Bool) : ℕ := dbM V * dbM V + dbM V * dbD V + dbD V * dbD V

/-! ### Blockdaten -/

theorem db_p0 (V : List Bool) : pExp ([true, true, false] ++ V) = 7 + pExp V := by
  rw [pExp_append]; rfl
theorem db_p1 (V : List Bool) : pExp ([true, false, true] ++ V) = 7 + pExp V := by
  rw [pExp_append]; rfl
theorem db_q0 (V : List Bool) : qExp ([true, true, false] ++ V) = 4 + qExp V := by
  rw [qExp_append]; rfl
theorem db_q1 (V : List Bool) : qExp ([true, false, true] ++ V) = 4 + qExp V := by
  rw [qExp_append]; rfl
theorem db_q2 (V : List Bool) : qExp ([false, true, true] ++ V) = 4 + qExp V := by
  rw [qExp_append]; rfl

theorem db_N0 (V : List Bool) :
    Nw ([true, true, false] ++ V) = 16 * 3 ^ qExp V + 128 * Nw V := by
  rw [numerator_append, show Nw [true, true, false] = 16 from rfl,
    show pExp [true, true, false] = 7 from rfl]
  ring

theorem db_N1 (V : List Bool) :
    Nw ([true, false, true] ++ V) = 12 * 3 ^ qExp V + 128 * Nw V := by
  rw [numerator_append, show Nw [true, false, true] = 12 from rfl,
    show pExp [true, false, true] = 7 from rfl]
  ring

theorem db_N2 (V : List Bool) :
    Nw ([false, true, true] ++ V) = 9 * 3 ^ qExp V + 128 * Nw V := by
  rw [numerator_append, show Nw [false, true, true] = 9 from rfl,
    show pExp [false, true, true] = 7 from rfl]
  ring

theorem db_Nw (V : List Bool) :
    Nw (dbWord V) = dbM V * (dbM V * (16 * 3 ^ qExp V + 128 * Nw V) +
      dbD V * (12 * 3 ^ qExp V + 128 * Nw V)) +
        dbD V * dbD V * (9 * 3 ^ qExp V + 128 * Nw V) := by
  unfold dbWord dbM dbD
  rw [numerator_append (([true, true, false] ++ V) ++ ([true, false, true] ++ V))
      ([false, true, true] ++ V),
    numerator_append ([true, true, false] ++ V) ([true, false, true] ++ V),
    pExp_append ([true, true, false] ++ V) ([true, false, true] ++ V),
    db_p0, db_p1, db_q1, db_q2, db_N0, db_N1, db_N2, pow_add 2 (7 + pExp V) (7 + pExp V)]

theorem db_alg (M D h n N : ℕ)
    (hN : N = M * (M * (16 * h + 128 * n) + D * (12 * h + 128 * n)) + D * D * (9 * h + 128 * n)) :
    N + h * D * (4 * M + 7 * D) = (16 * h + 128 * n) * (M * M + M * D + D * D) := by
  subst hN
  ring

/-! ### Teilerfremdheit von S zu 2 und 3 -/

theorem dbS_mod2 (V : List Bool) : dbS V % 2 = 1 := by
  have o3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have oM : Odd (dbM V) := o3.pow
  have eD : Even (dbD V) := (even_two : Even (2 : ℕ)).pow_of_ne_zero (by omega)
  have hS : Odd (dbS V) :=
    ((oM.mul oM).add_even (eD.mul_left (dbM V))).add_even (eD.mul_left (dbD V))
  exact Nat.odd_iff.mp hS

theorem dbS_mod3 (V : List Bool) : dbS V % 3 = 1 := by
  have hM : dbM V = 3 * 3 ^ (3 + qExp V) := by
    unfold dbM
    rw [show 4 + qExp V = (3 + qExp V) + 1 by omega, pow_succ]
    ring
  have hD : dbD V * dbD V % 3 = 1 := by
    unfold dbD
    rw [← mul_pow]
    norm_num [Nat.pow_mod]
  have e : dbS V = dbD V * dbD V +
      3 * (3 * 3 ^ (3 + qExp V) * 3 ^ (3 + qExp V) + 3 ^ (3 + qExp V) * dbD V) := by
    unfold dbS
    rw [hM]
    ring
  rw [e, Nat.add_mul_mod_self_left]
  exact hD

theorem dbS_cop2 (V : List Bool) : Nat.Coprime (dbS V) 2 := by
  have h := dbS_mod2 V
  refine ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_).symm
  omega

theorem dbS_cop3 (V : List Bool) : Nat.Coprime (dbS V) 3 := by
  have h := dbS_mod3 V
  refine ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr ?_).symm
  omega

/-! ### DB-1 -/

theorem db_gcd (V : List Bool) : Nat.gcd (dbS V) (Nw (dbWord V)) ∣ 37 := by
  have key := db_alg (dbM V) (dbD V) (3 ^ qExp V) (Nw V) _ (db_Nw V)
  have g1 : Nat.gcd (dbS V) (Nw (dbWord V)) ∣ dbS V := Nat.gcd_dvd_left _ _
  have g2 : Nat.gcd (dbS V) (Nw (dbWord V)) ∣ Nw (dbWord V) := Nat.gcd_dvd_right _ _
  have g3 : Nat.gcd (dbS V) (Nw (dbWord V)) ∣
      3 ^ qExp V * dbD V * (4 * dbM V + 7 * dbD V) := by
    have h : Nat.gcd (dbS V) (Nw (dbWord V)) ∣
        Nw (dbWord V) + 3 ^ qExp V * dbD V * (4 * dbM V + 7 * dbD V) := by
      rw [key]
      exact Dvd.dvd.mul_left g1 _
    exact (Nat.dvd_add_right g2).mp h
  have hcop : Nat.Coprime (dbS V) (3 ^ qExp V * dbD V) := by
    unfold dbD
    exact Nat.Coprime.mul_right ((dbS_cop3 V).pow_right _) ((dbS_cop2 V).pow_right _)
  have g4 : Nat.gcd (dbS V) (Nw (dbWord V)) ∣ 4 * dbM V + 7 * dbD V :=
    (Nat.Coprime.coprime_dvd_left g1 hcop).dvd_of_dvd_mul_left g3
  have id2 : 16 * dbS V + 3 * dbD V * (4 * dbM V + 7 * dbD V) =
      (4 * dbM V + 7 * dbD V) * (4 * dbM V) + 37 * (dbD V * dbD V) := by
    unfold dbS
    ring
  have g5 : Nat.gcd (dbS V) (Nw (dbWord V)) ∣
      (4 * dbM V + 7 * dbD V) * (4 * dbM V) + 37 * (dbD V * dbD V) := by
    rw [← id2]
    exact dvd_add (Dvd.dvd.mul_left g1 16) (Dvd.dvd.mul_left g4 _)
  have g6 : Nat.gcd (dbS V) (Nw (dbWord V)) ∣ 37 * (dbD V * dbD V) :=
    (Nat.dvd_add_right (Dvd.dvd.mul_right g4 _)).mp g5
  have hcD : Nat.Coprime (dbS V) (dbD V * dbD V) := by
    unfold dbD
    exact Nat.Coprime.mul_right ((dbS_cop2 V).pow_right _) ((dbS_cop2 V).pow_right _)
  exact (Nat.Coprime.coprime_dvd_left g1 hcD).dvd_of_dvd_mul_right g6

/-! ### DB-2 -/

theorem db_pExp (V : List Bool) : pExp (dbWord V) = 3 * (7 + pExp V) := by
  simp only [dbWord, pExp_append, pExp]
  omega

theorem db_qExp (V : List Bool) : qExp (dbWord V) = 3 * (4 + qExp V) := by
  simp only [dbWord, qExp_append, qExp]
  omega

theorem db_S_dvd (V : List Bool) {s : ℕ} (h : Trace (dbWord V) s s) :
    dbS V ∣ Nw (dbWord V) := by
  have hdvd := closed_trace_dvd h
  have hS : ((dbS V : ℕ) : ℤ) ∣ (2 : ℤ) ^ pExp (dbWord V) - 3 ^ qExp (dbWord V) := by
    rw [db_pExp, db_qExp, pow_mul', pow_mul']
    refine ⟨(2 : ℤ) ^ (7 + pExp V) - 3 ^ (4 + qExp V), ?_⟩
    simp only [dbS, dbM, dbD]
    push_cast
    ring
  exact Int.natCast_dvd_natCast.mp (dvd_trans hS hdvd)

theorem dbS_large (V : List Bool) : 128 * 128 ≤ dbS V := by
  have hD : 128 ≤ dbD V := by
    unfold dbD
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ (7 + pExp V) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact le_trans (Nat.mul_le_mul hD hD) (Nat.le_add_left _ _)

theorem no_db_cycle_base (V : List Bool) (s : ℕ) : ¬ Trace (dbWord V) s s := by
  intro h
  have hdiv := db_S_dvd V h
  have hg := db_gcd V
  rw [Nat.gcd_eq_left hdiv] at hg
  have h1 := Nat.le_of_dvd (by norm_num) hg
  have h2 := dbS_large V
  omega

/-- Drei-Block-Satz: Keine Rotation von (AAB V)(ABA V)(BAA V) hat einen geschlossenen Trace. -/
theorem no_db_cycle (V : List Bool) (k s : ℕ) : ¬ Trace ((dbWord V).rotate k) s s := by
  intro h
  rw [List.rotate_eq_drop_append_take_mod] at h
  obtain ⟨y, hy⟩ := trace_rotate h
  rw [List.take_append_drop] at hy
  exact no_db_cycle_base V y hy

end Collatz414
