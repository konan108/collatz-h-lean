module

public import Collatz.ZRClassify
public import Collatz.GapEllison

set_option linter.style.header false

/-!
# ZR-5: Ausschluss aller zulässigen Normalformwörter unter EllisonBound

* `nf_no_cycle_quarter`: Unter `QuarterGap 9` ist für kein zulässiges Normalformwort
  (NFParams, n ungerade) eine Rotation ein H-Zyklus. Weg: Δ ∣ N und gcd(Δ, N) ∣ 2^d + 1
  (ZR-3/ZR-4, `nf_gcd_of_params`) ⇒ Δ ≤ 2^(d+1) mit d = n − 2m < n; `QuarterGap 9` gibt
  2^(3p) ≤ Δ^4, also 3p ≤ 4(d + 1) — Widerspruch zu p = 8n + 6b.
* `nf_no_cycle_ellison`, `nf_no_cycle_ellison'`: dasselbe unter `EllisonBound`
  (über `ellison_quarter`), einmal mit NFParams, einmal mit gcd(b, n) = 1.
* `zr5_classified_quarter`, `zr5_classified`: für jedes nach ZR-2 klassifizierte Wort l
  (zwei disjunkte Rotations-Tausche UV → VU, n ungerade, V-Anzahl gerade, U-Mehrheit) ist
  keine Rotation des H-Worts ex l ein H-Zyklus. Die Bedingung „kein UUU/VVV“ wird nicht
  gebraucht.

EllisonBound bleibt sichtbare Satzhypothese (kein Axiom). Für d = 1, 3 gilt der Ausschluss
ohne Hypothese (`nf_no_cycle`).
-/

@[expose] public section

namespace Collatz414

/-! ### ZR-5: Ausschluss aller zulässigen m -/

/-- Kern: Unter `QuarterGap 9` (folgt aus EllisonBound) ist keine Rotation eines
Normalformworts ein H-Zyklus. Weg: Δ ∣ N und gcd(Δ, N) ∣ 2^d + 1 (ZR-3/ZR-4) geben
Δ ≤ 2^(d+1), d = n − 2m < n; mit 2^(3p) ≤ Δ^4 folgt 3p ≤ 4(d+1), aber p = 8n + 6b. -/
theorem nf_no_cycle_quarter (hQ : QuarterGap 9) {n b m t L : ℕ} (P : NFParams n b m t L)
    (hodd : n % 2 = 1) (r s : ℕ) : ¬ Trace ((nfWord n b m).rotate r) s s := by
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
  have hp := P.p_word
  have hb := P.hb
  have hm1 := P.hm1
  have hm2 := P.hm2
  generalize pExp (nfWord n b m) = p at hp hgap hΔ
  generalize qExp (nfWord n b m) = q at hgap hΔ
  have hcast : ((2 ^ p - 3 ^ q : ℕ) : ℤ) = (2 : ℤ) ^ p - 3 ^ q := by
    rw [Nat.cast_sub hgap.le]
    push_cast
    rfl
  rw [← hcast] at hΔ
  have hpos : 0 < 2 ^ p - 3 ^ q := Nat.sub_pos_of_lt hgap
  have hle : 2 ^ p - 3 ^ q ≤ 2 ^ (n - 2 * m) + 1 := by
    have h2 : (0 : ℤ) < 2 ^ (n - 2 * m) + 1 := by
      have := pow_pos (show (0 : ℤ) < 2 by norm_num) (n - 2 * m)
      omega
    have := Int.le_of_dvd h2 hΔ
    exact_mod_cast this
  have h1 : 2 ^ (n - 2 * m) + 1 ≤ 2 ^ (n - 2 * m + 1) := by
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := n - 2 * m)
    omega
  have hQ' := hQ p q (by omega) hgap
  have h4 := Nat.pow_le_pow_left (le_trans hle h1) 4
  rw [← pow_mul] at h4
  have h8 : (8 : ℕ) ^ p = 2 ^ (3 * p) := by
    rw [pow_mul]
    norm_num
  rw [h8] at hQ'
  have hexp := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (le_trans hQ' h4)
  omega

/-- ZR-5 für alle klassifizierten Wörter (ZR-2): Ist l ein zyklisches U/V-Wort ungerader
Länge mit gerader V-Anzahl und U-Mehrheit, dessen Rotation um t genau zwei disjunkte Tausche
UV → VU erzeugt, so ist keine Rotation des H-Worts ex l ein H-Zyklus (unter `QuarterGap 9`).
Die Bedingung „kein UUU/VVV“ wird dafür nicht gebraucht. -/
theorem zr5_classified_quarter (hQ : QuarterGap 9) {l : List Bool} {t a e : ℕ}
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
  exact nf_no_cycle_quarter hQ P hodd 0 z (by rwa [List.rotate_zero])

/-- ZR-5 unter EllisonBound, Fassung mit NFParams. -/
theorem nf_no_cycle_ellison (hE : EllisonBound) {n b m t L : ℕ} (P : NFParams n b m t L)
    (hodd : n % 2 = 1) (r s : ℕ) : ¬ Trace ((nfWord n b m).rotate r) s s :=
  nf_no_cycle_quarter (ellison_quarter hE) P hodd r s

/-- ZR-5 unter EllisonBound für alle zulässigen m: n ungerade, gcd(b, n) = 1, 4b < n,
b + 1 ≤ m, 2m < n; alle Rotationen und Startwerte. -/
theorem nf_no_cycle_ellison' (hE : EllisonBound) (n b m : ℕ) (hb : 0 < b) (hbn : 4 * b < n)
    (hm1 : b + 1 ≤ m) (hm2 : 2 * m < n) (hodd : n % 2 = 1) (hcop : Nat.Coprime b n)
    (r s : ℕ) : ¬ Trace ((nfWord n b m).rotate r) s s := by
  obtain ⟨t0, -, ht0⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega)
  exact nf_no_cycle_ellison hE (params_of_inv hb hbn hm1 hm2 ht0) hodd r s

/-- ZR-5 unter EllisonBound für alle nach ZR-2 klassifizierten Wörter. -/
theorem zr5_classified (hE : EllisonBound) {l : List Bool} {t a e : ℕ}
    (T : TwoSwapRot l t a e) (hodd : l.length % 2 = 1) (heven : l.count true % 2 = 0)
    (hU : 2 * l.count true < l.length) (r s : ℕ) : ¬ Trace ((ex l).rotate r) s s :=
  zr5_classified_quarter (ellison_quarter hE) T hodd heven hU r s

end Collatz414
