module

public import Collatz.ZRExclusion
public import Collatz.RotBasis
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

set_option linter.style.header false

/-!
# Zwei Rotations-Tausche: bedingungsloser Ausschluss über das Jacobi-Symbol

* `not_dvd_two_pow_odd_add_one`: D ≡ 5 (mod 8), d ungerade ⇒ D ∤ 2^d + 1. Aus D ∣ 2^d + 1
  mit d = 2h + 1 folgt (2^(h+1))² ≡ −2 (mod D), aber J(−2 | D) = −1. Gilt für zusammengesetztes D.
* `nf_no_cycle_all`: kein zulässiges Normalformwort (NFParams, n ungerade) hat eine Rotation,
  die ein H-Zyklus ist. Weg: Δ ∣ N, gcd(Δ, N) ∣ 2^d + 1 (`nf_gcd_of_params`), d = n − 2m
  ungerade, Δ ≡ 5 (mod 8) (`gap_mod8`).
* `zr_classified_all`: dasselbe für jedes nach ZR-2 klassifizierte Wort (U-Mehrheit).
* `two_swap_no_cycle`: Hauptsatz. Zyklisches U/V-Wort ungerader Länge, gerade V-Anzahl, eine
  Rotation erzeugt genau zwei disjunkte Tausche UV → VU ⇒ keine Rotation des H-Worts ist ein
  H-Zyklus. Fall V-Mehrheit: 3^q > 2^p (ρ_U·ρ_V = 3^12/2^19 > 1, ρ_V = 3^7/2^11 > 1).

Ohne EllisonBound, ohne QuarterGap, ohne RhinBound, ohne Verbot von UUU/VVV.
Idee des Jacobi-Schritts: ChatGPT-Gutachten vom 28.11.2026. Lokal vorab gebaut.
-/

@[expose] public section

namespace Collatz414

/-- Kernlemma: D ≡ 5 (mod 8) und d ungerade ⇒ D teilt 2^d + 1 nicht. -/
theorem not_dvd_two_pow_odd_add_one {D : ℕ} (hD : D % 8 = 5) {d : ℕ} (hd : d % 2 = 1) :
    ¬ (D : ℤ) ∣ 2 ^ d + 1 := by
  intro h
  have hDodd : Odd D := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-2) D = -1 := by
    rw [jacobiSym.at_neg_two hDodd]
    have h5 : (D : ZMod 8) = 5 := by
      rw [← ZMod.natCast_mod, hD]
      rfl
    rw [h5]
    rfl
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ
  obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
  refine ⟨(2 : ZMod D) ^ (k + 1), ?_⟩
  have hz : ((2 ^ (2 * k + 1) + 1 : ℤ) : ZMod D) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  push_cast at hz ⊢
  linear_combination (-2 : ZMod D) * hz

/-- Alle zulässigen Normalformwörter: keine Rotation ist ein H-Zyklus (ohne Hypothese). -/
theorem nf_no_cycle_all {n b m t L : ℕ} (P : NFParams n b m t L) (hodd : n % 2 = 1)
    (r s : ℕ) : ¬ Trace ((nfWord n b m).rotate r) s s := by
  intro h
  rw [List.rotate_eq_drop_append_take_mod] at h
  obtain ⟨y, hy⟩ := trace_rotate h
  rw [List.take_append_drop] at hy
  have hdv := closed_trace_dvd hy
  have hB : false ∈ nfWord n b m := by
    rw [P.word_split]
    simp [Uh]
  have hgap := (closed_gap_pos hy hB).1
  have hg := (nf_gcd_of_params P hodd).1
  have hΔ := dvd_trans (dvd_gcd dvd_rfl hdv) hg
  have hqo := nf_odd P hodd
  have hp := P.p_word
  have hm2 := P.hm2
  have hd : (n - 2 * m) % 2 = 1 := by omega
  have hp3 : 3 ≤ pExp (nfWord n b m) := by
    rw [hp]
    omega
  have h8 := gap_mod8 hp3 hqo
  generalize pExp (nfWord n b m) = p at hgap hΔ h8
  generalize qExp (nfWord n b m) = q at hgap hΔ h8
  have hcast : ((2 ^ p - 3 ^ q : ℕ) : ℤ) = (2 : ℤ) ^ p - 3 ^ q := by
    rw [Nat.cast_sub hgap.le]
    push_cast
    rfl
  rw [← hcast] at hΔ h8
  have hD : (2 ^ p - 3 ^ q) % 8 = 5 := by
    have h8' := h8
    unfold Int.ModEq at h8'
    omega
  exact not_dvd_two_pow_odd_add_one hD hd hΔ

/-- Jedes nach ZR-2 klassifizierte Wort (U-Mehrheit): keine Rotation des H-Worts ist ein
H-Zyklus (ohne Hypothese, ohne Bedingung kein UUU/VVV). -/
theorem zr_classified_all {l : List Bool} {t a e : ℕ}
    (T : TwoSwapRot l t a e) (hodd : l.length % 2 = 1) (heven : l.count true % 2 = 0)
    (hU : 2 * l.count true < l.length) (r s : ℕ) : ¬ Trace ((ex l).rotate r) s s := by
  intro h
  obtain ⟨b, m, r', hr', -, hbt, hm1, hm2, hrot, hc⟩ := T.classify hodd heven
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0] at hbt; simp at hbt
    · exact h0
  have P := params_of_inv hb0 (by omega) hm1 hm2 hbt
  rw [List.rotate_eq_drop_append_take_mod] at h
  obtain ⟨y, hy⟩ := trace_rotate h
  rw [List.take_append_drop] at hy
  have e1 : ex l = ex (l.take r') ++ ex (l.drop r') := by
    rw [← ex_append, List.take_append_drop]
  rw [e1] at hy
  obtain ⟨z, hz⟩ := trace_rotate hy
  have e2 : ex (l.drop r') ++ ex (l.take r') = nfWord l.length b m := by
    rw [← ex_append, ← List.rotate_eq_drop_append_take hr'.le, hrot]
    rfl
  rw [e2] at hz
  exact nf_no_cycle_all P hodd 0 z (by rwa [List.rotate_zero])

/-- V-Mehrheit: das H-Wort hat 3^q > 2^p. -/
theorem ex_gap_neg {l : List Bool} (hodd : l.length % 2 = 1)
    (hV : l.length ≤ 2 * l.count true) : 2 ^ pExp (ex l) < 3 ^ qExp (ex l) := by
  have hc := List.count_le_length (a := true) (l := l)
  obtain ⟨i, k, hn, hj, hk⟩ : ∃ i k, l.length = 2 * i + k ∧ l.count true = i + k ∧ 1 ≤ k :=
    ⟨l.length - l.count true, 2 * l.count true - l.length, by omega, by omega, by omega⟩
  rw [pExp_ex, qExp_ex, hn, hj]
  have ep : 8 * (2 * i + k) + 3 * (i + k) = 19 * i + 11 * k := by ring
  have eq : 5 * (2 * i + k) + 2 * (i + k) = 12 * i + 7 * k := by ring
  rw [ep, eq, pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_mul]
  have h1 : (2 ^ 19) ^ i ≤ (3 ^ 12) ^ i := Nat.pow_le_pow_left (by norm_num) i
  have h2 : (2 ^ 11) ^ k < (3 ^ 7) ^ k := Nat.pow_lt_pow_left (by norm_num) (by omega)
  calc (2 ^ 19) ^ i * (2 ^ 11) ^ k ≤ (3 ^ 12) ^ i * (2 ^ 11) ^ k := Nat.mul_le_mul_right _ h1
    _ < (3 ^ 12) ^ i * (3 ^ 7) ^ k := Nat.mul_lt_mul_of_pos_left h2 (by positivity)

theorem false_mem_ex {l : List Bool} (hl : l ≠ []) : false ∈ ex l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons c l =>
    cases c
    · simp [ex, Uh]
    · simp [ex, Vh]

/-- Hauptsatz: Ist l ein zyklisches U/V-Wort ungerader Länge mit gerader V-Anzahl und
unterscheidet sich seine Rotation um t genau durch zwei disjunkte Tausche UV → VU, so ist
keine Rotation des H-Worts ex l für irgendeinen Startwert ein H-Zyklus. -/
theorem two_swap_no_cycle {l : List Bool} {t a e : ℕ}
    (T : TwoSwapRot l t a e) (hodd : l.length % 2 = 1) (heven : l.count true % 2 = 0)
    (r s : ℕ) : ¬ Trace ((ex l).rotate r) s s := by
  by_cases hU : 2 * l.count true < l.length
  · exact zr_classified_all T hodd heven hU r s
  · intro h
    have hl : l ≠ [] := by
      rintro rfl
      simp at hodd
    have hB : false ∈ (ex l).rotate r := List.mem_rotate.mpr (false_mem_ex hl)
    have hgap := (closed_gap_pos h hB).1
    rw [pExp_rotate, qExp_rotate] at hgap
    have := ex_gap_neg hodd (by omega)
    omega

end Collatz414
