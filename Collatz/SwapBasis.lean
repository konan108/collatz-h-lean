module

public import Collatz.ManySwap

set_option linter.style.header false

/-!
# Basis für Tauschargumente

Aus DoubleSwap ausgelagert (28.11.2026); die Familie w_k = X^(k+3)·Y·X^k·Y ist ein Spezialfall
der Normalformwörter (NormalForm) und wurde archiviert. Beweise unverändert übernommen.

* Blöcke `Uh` = B²A, `Vh` = B³A mit Exponenten und Zählern.
* `gap_cop`: Teiler von 2^p − 3^q sind zu 2 und 3 teilerfremd.
* `gt1`: q·p_T = p·q_T + 3, g ∣ 2^p − 3^q, g ∣ 2^p_T + 3^q_T ⇒ g ∣ 7.
* `ldiff`, `double_diff`: Zählerdifferenzen bei Ersetzung gleich zusammengesetzter Teilwörter.
* `rot_gap_dvd`: Teilbarkeit durch Teiler von Δ überträgt sich auf die Rotation.
* `wpow_count`: Buchstabenzahl von Potenzwörtern.
-/

@[expose] public section

namespace Collatz414

/-! ### Blöcke -/

def Uh : List Bool := [false, false, true]
def Vh : List Bool := [false, false, false, true]

theorem Uh_p : pExp Uh = 8 := rfl
theorem Uh_q : qExp Uh = 5 := rfl
theorem Vh_p : pExp Vh = 11 := rfl
theorem Vh_q : qExp Vh = 7 := rfl
theorem VU_N : Nw (Vh ++ Uh) = 262641 := rfl
theorem UV_N : Nw (Uh ++ Vh) = 278193 := rfl

/-! ### Teilbarkeit und Zählerdifferenzen -/

theorem gap_cop {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) {g : ℤ} (h : g ∣ (2 : ℤ) ^ p - 3 ^ q) :
    IsCoprime g 2 ∧ IsCoprime g 3 := by
  constructor
  · refine (Int.prime_two.irreducible.coprime_iff_not_dvd.mpr ?_).symm
    intro h2
    have h22 : (2 : ℤ) ∣ 2 ^ p := dvd_pow_self 2 hp
    have h23 : (2 : ℤ) ∣ 3 ^ q := by
      have h' := dvd_sub h22 (dvd_trans h2 h)
      have e : (2 : ℤ) ^ p - ((2 : ℤ) ^ p - 3 ^ q) = 3 ^ q := by ring
      rwa [e] at h'
    have := Int.prime_two.dvd_of_dvd_pow h23
    norm_num at this
  · refine (Int.prime_three.irreducible.coprime_iff_not_dvd.mpr ?_).symm
    intro h3
    have h33 : (3 : ℤ) ∣ 3 ^ q := dvd_pow_self 3 hq
    have h32 : (3 : ℤ) ∣ 2 ^ p := by
      have h' := dvd_add (dvd_trans h3 h) h33
      have e : (2 : ℤ) ^ p - 3 ^ q + 3 ^ q = 2 ^ p := by ring
      rwa [e] at h'
    have := Int.prime_three.dvd_of_dvd_pow h32
    norm_num at this

/-- GT-1: q·p_T = p·q_T + 3 und g teilt 2^p − 3^q sowie 2^p_T + 3^q_T ⇒ g ∣ 7. -/
theorem gt1 {p q pT qT : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (hdet : q * pT = p * qT + 3) {g : ℤ}
    (h1 : g ∣ (2 : ℤ) ^ p - 3 ^ q) (h2 : g ∣ (2 : ℤ) ^ pT + 3 ^ qT) : g ∣ 7 := by
  obtain ⟨c2, c3⟩ := gap_cop hp hq h1
  have e1 : (3 : ℤ) ^ q ≡ 2 ^ p [ZMOD g] := Int.modEq_iff_dvd.mpr h1
  have e2' : -(3 : ℤ) ^ qT ≡ 2 ^ pT [ZMOD g] :=
    Int.modEq_iff_dvd.mpr (by rw [sub_neg_eq_add]; exact h2)
  have e2 : ((3 : ℤ) ^ qT) ^ 2 ≡ ((2 : ℤ) ^ pT) ^ 2 [ZMOD g] := by
    have := e2'.pow 2
    rwa [neg_sq] at this
  have h63 : g ∣ 63 := by
    have hA : ((3 : ℤ) ^ q) ^ (2 * qT) ≡ ((2 : ℤ) ^ p) ^ (2 * qT) [ZMOD g] := e1.pow _
    have hB : ((3 : ℤ) ^ qT) ^ (2 * q) ≡ ((2 : ℤ) ^ pT) ^ (2 * q) [ZMOD g] := by
      have := e2.pow q
      rwa [← pow_mul ((3 : ℤ) ^ qT) 2 q, ← pow_mul ((2 : ℤ) ^ pT) 2 q] at this
    have eX : ((2 : ℤ) ^ pT) ^ (2 * q) = ((2 : ℤ) ^ p) ^ (2 * qT) * 64 := by
      rw [← pow_mul, ← pow_mul, show pT * (2 * q) = p * (2 * qT) + 6 by linarith, pow_add]
      norm_num
    have e3 : ((3 : ℤ) ^ qT) ^ (2 * q) = ((3 : ℤ) ^ q) ^ (2 * qT) := by
      rw [← pow_mul, ← pow_mul]
      ring_nf
    have hfin : ((2 : ℤ) ^ p) ^ (2 * qT) * 64 ≡ ((2 : ℤ) ^ p) ^ (2 * qT) [ZMOD g] :=
      calc ((2 : ℤ) ^ p) ^ (2 * qT) * 64 = ((2 : ℤ) ^ pT) ^ (2 * q) := eX.symm
        _ ≡ ((3 : ℤ) ^ qT) ^ (2 * q) [ZMOD g] := hB.symm
        _ = ((3 : ℤ) ^ q) ^ (2 * qT) := e3
        _ ≡ ((2 : ℤ) ^ p) ^ (2 * qT) [ZMOD g] := hA
    have hd := hfin.dvd
    have e : ((2 : ℤ) ^ p) ^ (2 * qT) - ((2 : ℤ) ^ p) ^ (2 * qT) * 64 =
        -(((2 : ℤ) ^ p) ^ (2 * qT) * 63) := by ring
    rw [e, dvd_neg] at hd
    exact (c2.pow_right.pow_right).dvd_of_dvd_mul_left hd
  have h728 : g ∣ 728 := by
    have hA : ((2 : ℤ) ^ p) ^ (2 * pT) ≡ ((3 : ℤ) ^ q) ^ (2 * pT) [ZMOD g] := e1.symm.pow _
    have hB : ((3 : ℤ) ^ qT) ^ (2 * p) ≡ ((2 : ℤ) ^ pT) ^ (2 * p) [ZMOD g] := by
      have := e2.pow p
      rwa [← pow_mul ((3 : ℤ) ^ qT) 2 p, ← pow_mul ((2 : ℤ) ^ pT) 2 p] at this
    have eY : ((3 : ℤ) ^ q) ^ (2 * pT) = ((3 : ℤ) ^ qT) ^ (2 * p) * 729 := by
      rw [← pow_mul, ← pow_mul, show q * (2 * pT) = qT * (2 * p) + 6 by linarith, pow_add]
      norm_num
    have e4 : ((2 : ℤ) ^ pT) ^ (2 * p) = ((2 : ℤ) ^ p) ^ (2 * pT) := by
      rw [← pow_mul, ← pow_mul]
      ring_nf
    have hfin : ((3 : ℤ) ^ qT) ^ (2 * p) * 729 ≡ ((3 : ℤ) ^ qT) ^ (2 * p) [ZMOD g] :=
      calc ((3 : ℤ) ^ qT) ^ (2 * p) * 729 = ((3 : ℤ) ^ q) ^ (2 * pT) := eY.symm
        _ ≡ ((2 : ℤ) ^ p) ^ (2 * pT) [ZMOD g] := hA.symm
        _ = ((2 : ℤ) ^ pT) ^ (2 * p) := e4.symm
        _ ≡ ((3 : ℤ) ^ qT) ^ (2 * p) [ZMOD g] := hB.symm
    have hd := hfin.dvd
    have e : ((3 : ℤ) ^ qT) ^ (2 * p) - ((3 : ℤ) ^ qT) ^ (2 * p) * 729 =
        -(((3 : ℤ) ^ qT) ^ (2 * p) * 728) := by ring
    rw [e, dvd_neg] at hd
    exact (c3.pow_right.pow_right).dvd_of_dvd_mul_left hd
  have e7 : (7 : ℤ) = 2 * 728 - 23 * 63 := by norm_num
  rw [e7]
  exact dvd_sub (dvd_mul_of_dvd_right h728 2) (dvd_mul_of_dvd_right h63 23)

theorem ldiff (P X Y Q : List Bool) (hp : pExp X = pExp Y) (hq : qExp X = qExp Y) :
    (Nw (P ++ X ++ Q) : ℤ) - Nw (P ++ Y ++ Q) =
      2 ^ pExp P * 3 ^ qExp Q * ((Nw X : ℤ) - Nw Y) := by
  have h := local_identity P X Y Q hp hq
  have h' : ((Nw (P ++ X ++ Q) + 2 ^ pExp P * 3 ^ qExp Q * Nw Y : ℕ) : ℤ) =
      ((Nw (P ++ Y ++ Q) + 2 ^ pExp P * 3 ^ qExp Q * Nw X : ℕ) : ℤ) := by rw [h]
  push_cast at h'
  linear_combination h'

theorem double_diff (P X Y Z Q : List Bool) (hp : pExp X = pExp Y) (hq : qExp X = qExp Y) :
    (Nw (P ++ X ++ Z ++ X ++ Q) : ℤ) - Nw (P ++ Y ++ Z ++ Y ++ Q) =
      ((Nw X : ℤ) - Nw Y) * 2 ^ pExp P * 3 ^ qExp Q *
        (2 ^ (pExp X + pExp Z) + 3 ^ (qExp Z + qExp Y)) := by
  have e1 := ldiff (P ++ X ++ Z) X Y Q hp hq
  have e2 := ldiff P X Y (Z ++ Y ++ Q) hp hq
  rw [show P ++ X ++ (Z ++ Y ++ Q) = P ++ X ++ Z ++ Y ++ Q by simp,
    show P ++ Y ++ (Z ++ Y ++ Q) = P ++ Y ++ Z ++ Y ++ Q by simp] at e2
  simp only [pExp_append] at e1
  simp only [qExp_append] at e2
  linear_combination e1 + e2

theorem rot_gap_dvd (X Y : List Bool) {g : ℤ} (hg2 : IsCoprime g 2)
    (hgΔ : g ∣ (2 : ℤ) ^ (pExp X + pExp Y) - 3 ^ (qExp X + qExp Y))
    (hgN : g ∣ (Nw (X ++ Y) : ℤ)) : g ∣ (Nw (Y ++ X) : ℤ) := by
  have key : (2 : ℤ) ^ pExp X * Nw (Y ++ X) = 3 ^ qExp X * Nw (X ++ Y) +
      ((2 : ℤ) ^ (pExp X + pExp Y) - 3 ^ (qExp X + qExp Y)) * Nw X := by
    rw [numerator_append Y X, numerator_append X Y]
    push_cast
    ring
  have h : g ∣ (2 : ℤ) ^ pExp X * Nw (Y ++ X) := by
    rw [key]
    exact dvd_add (Dvd.dvd.mul_left hgN _) (Dvd.dvd.mul_right hgΔ _)
  exact hg2.pow_right.dvd_of_dvd_mul_left h

/-! ### Struktur -/

theorem wpow_count (W : List Bool) (c : Bool) (k : ℕ) :
    (wpow W k).count c = k * W.count c := by
  induction k with
  | zero => simp [wpow_zero]
  | succ k ih =>
    rw [wpow_succ, List.count_append, ih]
    ring

end Collatz414
