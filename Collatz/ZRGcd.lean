module

public import Collatz.SwapBasis

set_option linter.style.header false

/-!
# ZR-4: vorzeichenscharfe ggT-Schranke für zwei gleichgerichtete Tausche

* `gcd_bound_d`: p gerade, q ungerade, p·q_T = q·p_T + d, g ∣ 2^p − 3^q und
  g ∣ 2^p_T + 3^q_T ⇒ g ∣ 2^d + 1 und g ∣ 3^d − 1.
* `swap_pair_gcd` (abstrakt über Wörter): Ist A ++ B = P·UV·Z·UV·Q und B ++ A = P·VU·Z·VU·Q
  (U = B²A, V = B³A), sind p(AB) gerade und q(AB) ungerade und gilt
  p·q(UVZ) = q·p(UVZ) + d, so teilt gcd(Δ, N(AB)) sowohl 2^d + 1 als auch 3^d − 1.
* `swap_pair_no_cycle`: Für d = 1 oder d = 3 ist gcd(Δ, N) = ±1, und wegen Δ ≡ 5 (mod 8)
  ist keine Rotation von A ++ B ein H-Zyklus.

Ohne EllisonBound und RhinBound. Die kombinatorischen Voraussetzungen (Zerlegung,
Parität, Determinante) werden in ZR-3 für die Normalformwörter nachgewiesen.
-/

@[expose] public section

namespace Collatz414

/-! ### Arithmetischer Kern -/

theorem gcd_bound_d {p q pT qT d : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (hpe : Even p) (hqo : Odd q)
    (hdet : p * qT = q * pT + d) {g : ℤ}
    (h1 : g ∣ (2 : ℤ) ^ p - 3 ^ q) (h2 : g ∣ (2 : ℤ) ^ pT + 3 ^ qT) :
    g ∣ 2 ^ d + 1 ∧ g ∣ 3 ^ d - 1 := by
  obtain ⟨c2, c3⟩ := gap_cop hp hq h1
  have e1 : (3 : ℤ) ^ q ≡ 2 ^ p [ZMOD g] := Int.modEq_iff_dvd.mpr h1
  have e2 : -(3 : ℤ) ^ qT ≡ 2 ^ pT [ZMOD g] :=
    Int.modEq_iff_dvd.mpr (by rw [sub_neg_eq_add]; exact h2)
  constructor
  · have hA : ((3 : ℤ) ^ q) ^ qT ≡ ((2 : ℤ) ^ p) ^ qT [ZMOD g] := e1.pow _
    have hB : ((3 : ℤ) ^ qT) ^ q ≡ -((2 : ℤ) ^ pT) ^ q [ZMOD g] := by
      have h := e2.pow q
      rw [hqo.neg_pow] at h
      have h' := h.neg
      rwa [neg_neg] at h'
    have eA : ((2 : ℤ) ^ p) ^ qT = ((2 : ℤ) ^ pT) ^ q * 2 ^ d := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      linarith
    have eB : ((3 : ℤ) ^ q) ^ qT = ((3 : ℤ) ^ qT) ^ q := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    have hfin : ((2 : ℤ) ^ pT) ^ q * 2 ^ d ≡ -((2 : ℤ) ^ pT) ^ q [ZMOD g] :=
      calc ((2 : ℤ) ^ pT) ^ q * 2 ^ d = ((2 : ℤ) ^ p) ^ qT := eA.symm
        _ ≡ ((3 : ℤ) ^ q) ^ qT [ZMOD g] := hA.symm
        _ = ((3 : ℤ) ^ qT) ^ q := eB
        _ ≡ -((2 : ℤ) ^ pT) ^ q [ZMOD g] := hB
    have hd := hfin.dvd
    have e : -((2 : ℤ) ^ pT) ^ q - ((2 : ℤ) ^ pT) ^ q * 2 ^ d =
        -(((2 : ℤ) ^ pT) ^ q * (2 ^ d + 1)) := by ring
    rw [e, dvd_neg] at hd
    exact (c2.pow_right.pow_right).dvd_of_dvd_mul_left hd
  · have hA : ((2 : ℤ) ^ p) ^ pT ≡ ((3 : ℤ) ^ q) ^ pT [ZMOD g] := e1.symm.pow _
    have hB : ((3 : ℤ) ^ qT) ^ p ≡ ((2 : ℤ) ^ pT) ^ p [ZMOD g] := by
      have h := e2.pow p
      rwa [hpe.neg_pow] at h
    have eC : ((3 : ℤ) ^ qT) ^ p = ((3 : ℤ) ^ q) ^ pT * 3 ^ d := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      linarith
    have eD : ((2 : ℤ) ^ p) ^ pT = ((2 : ℤ) ^ pT) ^ p := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    have hfin : ((3 : ℤ) ^ q) ^ pT * 3 ^ d ≡ ((3 : ℤ) ^ q) ^ pT [ZMOD g] :=
      calc ((3 : ℤ) ^ q) ^ pT * 3 ^ d = ((3 : ℤ) ^ qT) ^ p := eC.symm
        _ ≡ ((2 : ℤ) ^ pT) ^ p [ZMOD g] := hB
        _ = ((2 : ℤ) ^ p) ^ pT := eD.symm
        _ ≡ ((3 : ℤ) ^ q) ^ pT [ZMOD g] := hA
    have hd := hfin.dvd
    have e : ((3 : ℤ) ^ q) ^ pT - ((3 : ℤ) ^ q) ^ pT * 3 ^ d =
        -(((3 : ℤ) ^ q) ^ pT * (3 ^ d - 1)) := by ring
    rw [e, dvd_neg] at hd
    exact (c3.pow_right.pow_right).dvd_of_dvd_mul_left hd

theorem gcd_bound_unit {d : ℕ} (hd : d = 1 ∨ d = 3) {g : ℤ}
    (h : g ∣ 2 ^ d + 1 ∧ g ∣ 3 ^ d - 1) : g ∣ 1 := by
  obtain ⟨h2, h3⟩ := h
  rcases hd with rfl | rfl
  · norm_num at h2 h3
    have e : (1 : ℤ) = 3 - 2 := by norm_num
    rw [e]
    exact dvd_sub h2 h3
  · norm_num at h2 h3
    have e : (1 : ℤ) = 3 * 9 - 26 := by norm_num
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right h2 3) h3

/-- Δ = 2^p − 3^q ≡ 5 (mod 8) für p ≥ 3 und ungerades q. -/
theorem gap_mod8 {p q : ℕ} (hp : 3 ≤ p) (hqo : Odd q) : (2 : ℤ) ^ p - 3 ^ q ≡ 5 [ZMOD 8] := by
  have h0 : (2 : ℤ) ^ p ≡ 0 [ZMOD 8] := by
    apply Int.modEq_zero_iff_dvd.mpr
    have h8 : (8 : ℤ) = 2 ^ 3 := by norm_num
    rw [h8]
    exact pow_dvd_pow 2 hp
  obtain ⟨k, rfl⟩ := hqo
  have h9 : (9 : ℤ) ^ k ≡ 1 ^ k [ZMOD 8] := (show (9 : ℤ) ≡ 1 [ZMOD 8] by decide).pow k
  have h3 : (3 : ℤ) ^ (2 * k + 1) ≡ 3 [ZMOD 8] := by
    have e : (3 : ℤ) ^ (2 * k + 1) = 9 ^ k * 3 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [e]
    have h := h9.mul_right 3
    rwa [one_pow, one_mul] at h
  exact (h0.sub h3).trans (by decide)

/-! ### Abstrakter Satz über Wörter -/

theorem swap_pair_gcd (A B P Z Q : List Bool) (d : ℕ)
    (hw : A ++ B = P ++ (Uh ++ Vh) ++ Z ++ (Uh ++ Vh) ++ Q)
    (hw' : B ++ A = P ++ (Vh ++ Uh) ++ Z ++ (Vh ++ Uh) ++ Q)
    (hpe : Even (pExp (A ++ B))) (hqo : Odd (qExp (A ++ B)))
    (hdet : pExp (A ++ B) * qExp (Uh ++ Vh ++ Z) = qExp (A ++ B) * pExp (Uh ++ Vh ++ Z) + d) :
    gcd ((2 : ℤ) ^ pExp (A ++ B) - 3 ^ qExp (A ++ B)) (Nw (A ++ B) : ℤ) ∣ 2 ^ d + 1 ∧
      gcd ((2 : ℤ) ^ pExp (A ++ B) - 3 ^ qExp (A ++ B)) (Nw (A ++ B) : ℤ) ∣ 3 ^ d - 1 := by
  set g := gcd ((2 : ℤ) ^ pExp (A ++ B) - 3 ^ qExp (A ++ B)) (Nw (A ++ B) : ℤ) with hg
  have hgΔ : g ∣ (2 : ℤ) ^ pExp (A ++ B) - 3 ^ qExp (A ++ B) := gcd_dvd_left _ _
  have hgN : g ∣ (Nw (A ++ B) : ℤ) := gcd_dvd_right _ _
  have hp0 : pExp (A ++ B) ≠ 0 := by
    rw [hw]
    simp only [pExp_append, Uh_p, Vh_p]
    omega
  have hq0 : qExp (A ++ B) ≠ 0 := by
    rw [hw]
    simp only [qExp_append, Uh_q, Vh_q]
    omega
  obtain ⟨c2, c3⟩ := gap_cop hp0 hq0 hgΔ
  have hgΔ' : g ∣ (2 : ℤ) ^ (pExp A + pExp B) - 3 ^ (qExp A + qExp B) := by
    rw [← pExp_append, ← qExp_append]
    exact hgΔ
  have hrot := rot_gap_dvd A B c2 hgΔ' hgN
  rw [hw] at hgN
  rw [hw'] at hrot
  have hpUV : pExp (Uh ++ Vh) = pExp (Vh ++ Uh) := rfl
  have hqUV : qExp (Uh ++ Vh) = qExp (Vh ++ Uh) := rfl
  have hdiff := double_diff P (Uh ++ Vh) (Vh ++ Uh) Z Q hpUV hqUV
  have hgd := dvd_sub hgN hrot
  rw [hdiff, UV_N, VU_N] at hgd
  have hgd' : g ∣ (2 ^ 6 * 3 ^ 5 * 2 ^ pExp P * 3 ^ qExp Q) *
      ((2 : ℤ) ^ pExp (Uh ++ Vh ++ Z) + 3 ^ qExp (Uh ++ Vh ++ Z)) := by
    convert hgd using 1
    rw [pExp_append (Uh ++ Vh) Z, qExp_append (Uh ++ Vh) Z,
      show qExp (Vh ++ Uh) = 12 from rfl, show qExp (Uh ++ Vh) = 12 from rfl,
      show pExp (Uh ++ Vh) = 19 from rfl]
    push_cast
    ring
  have hc : IsCoprime g (2 ^ 6 * 3 ^ 5 * 2 ^ pExp P * 3 ^ qExp Q) :=
    ((c2.pow_right.mul_right c3.pow_right).mul_right c2.pow_right).mul_right c3.pow_right
  have hS := hc.dvd_of_dvd_mul_left hgd'
  exact gcd_bound_d hp0 hq0 hpe hqo hdet hgΔ hS

/-- ZR-4, Fälle d = 1 und d = 3: keine Rotation von A ++ B ist ein H-Zyklus. -/
theorem swap_pair_no_cycle (A B P Z Q : List Bool) (d : ℕ) (hd : d = 1 ∨ d = 3)
    (hw : A ++ B = P ++ (Uh ++ Vh) ++ Z ++ (Uh ++ Vh) ++ Q)
    (hw' : B ++ A = P ++ (Vh ++ Uh) ++ Z ++ (Vh ++ Uh) ++ Q)
    (hpe : Even (pExp (A ++ B))) (hqo : Odd (qExp (A ++ B)))
    (hdet : pExp (A ++ B) * qExp (Uh ++ Vh ++ Z) = qExp (A ++ B) * pExp (Uh ++ Vh ++ Z) + d)
    (r s : ℕ) : ¬ Trace ((A ++ B).rotate r) s s := by
  intro h
  rw [List.rotate_eq_drop_append_take_mod] at h
  obtain ⟨y, hy⟩ := trace_rotate h
  rw [List.take_append_drop] at hy
  have hdv := closed_trace_dvd hy
  have h1 : (2 : ℤ) ^ pExp (A ++ B) - 3 ^ qExp (A ++ B) ∣ 1 :=
    dvd_trans (dvd_gcd dvd_rfl hdv)
      (gcd_bound_unit hd (swap_pair_gcd A B P Z Q d hw hw' hpe hqo hdet))
  have hp3 : 3 ≤ pExp (A ++ B) := by
    rw [hw]
    simp only [pExp_append, Uh_p, Vh_p]
    omega
  have h8 := gap_mod8 hp3 hqo
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h1) with he | he
  · rw [he] at h8
    exact absurd h8 (by decide)
  · rw [he] at h8
    exact absurd h8 (by decide)

end Collatz414
