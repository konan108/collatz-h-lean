module

public import Collatz.WfamExclusion

set_option linter.style.header false

/-!
# Exakte ggT-Formel für eine lokale Ersetzung in einem Potenzwort

Für ein nichtleeres Wort U, M = 3^q(U), D = 2^p(U) und
S_k = ∑_{i<k} D^i·M^(k−1−i) (`geoS M D k`, rekursiv S_{k+1} = M^k + D·S_k) gilt
N(U^k) = N(U)·S_k und D^k − M^k = (D − M)·S_k.

* LE-1 `local_gcd`: Ist U^k = P ++ X ++ Q und haben X, Y dieselben Exponenten, so gilt
  gcd(S_k, N(P ++ Y ++ Q)) = gcd(S_k, dist(N X, N Y)). Die Ersetzung darf Blockgrenzen
  überschreiten. Weg: N(PXQ) + c·N(Y) = N(PYQ) + c·N(X) mit c = 2^p(P)·3^q(Q); S_k ist
  teilerfremd zu 6.
* LE-2 `local_no_cycle`: Aus S_k ∤ dist(N X, N Y) folgt, dass keine Rotation von
  P ++ Y ++ Q einen geschlossenen Trace hat.
* LE-3 `le3_gcd`, `no_le3_cycle`: Für jedes V und j ∈ ℕ (k = j + 2) ist
  (ABVB)(AAVA)(ABVA)^j ausgeschlossen; hier ist gcd(S_k, N(w)) = gcd(S_k, 7).

Ohne EllisonBound und RhinBound.
-/

@[expose] public section

namespace Collatz414

/-! ### Die geometrische Summe S_k -/

/-- S_k = ∑_{i<k} D^i M^(k−1−i), rekursiv S_{k+1} = M^k + D·S_k. -/
def geoS (M D : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => M ^ k + D * geoS M D k

theorem geoS_alt (M D k : ℕ) : geoS M D (k + 1) = D ^ k + M * geoS M D k := by
  induction k with
  | zero => simp [geoS]
  | succ k ih =>
    change M ^ (k + 1) + D * geoS M D (k + 1) = D ^ (k + 1) + M * (M ^ k + D * geoS M D k)
    rw [ih]
    ring

theorem geoS_factor (M D k : ℕ) :
    (D : ℤ) ^ k - (M : ℤ) ^ k = ((D : ℤ) - M) * (geoS M D k : ℤ) := by
  induction k with
  | zero => simp [geoS]
  | succ k ih =>
    rw [show geoS M D (k + 1) = M ^ k + D * geoS M D k from rfl]
    push_cast
    linear_combination (D : ℤ) * ih

theorem wpow_Nw (U : List Bool) (k : ℕ) :
    Nw (wpow U k) = Nw U * geoS (3 ^ qExp U) (2 ^ pExp U) k := by
  induction k with
  | zero => simp [wpow_zero, Nw, geoS]
  | succ k ih =>
    rw [wpow_succ, numerator_append, qExp_wpow, ih, pow_mul,
      show geoS (3 ^ qExp U) (2 ^ pExp U) (k + 1) =
        (3 ^ qExp U) ^ k + 2 ^ pExp U * geoS (3 ^ qExp U) (2 ^ pExp U) k from rfl]
    ring

theorem nonempty_exps {U : List Bool} (hU : U ≠ []) : 2 ≤ pExp U ∧ 1 ≤ qExp U := by
  cases U with
  | nil => exact absurd rfl hU
  | cons c U' => cases c <;> simp only [pExp, qExp] <;> omega

theorem geoS_cop2 {U : List Bool} (hU : U ≠ []) {k : ℕ} (hk : 1 ≤ k) :
    Nat.Coprime (geoS (3 ^ qExp U) (2 ^ pExp U) k) 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have he := nonempty_exps hU
  have o3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have oM : Odd (3 ^ qExp U) := o3.pow
  have eD : Even (2 ^ pExp U) := (even_two : Even (2 : ℕ)).pow_of_ne_zero (by omega)
  have hodd : Odd (geoS (3 ^ qExp U) (2 ^ pExp U) (j + 1)) :=
    (oM.pow).add_even (eD.mul_right _)
  have h2 := Nat.odd_iff.mp hodd
  refine ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_).symm
  omega

theorem geoS_cop3 {U : List Bool} (hU : U ≠ []) {k : ℕ} (hk : 1 ≤ k) :
    Nat.Coprime (geoS (3 ^ qExp U) (2 ^ pExp U) k) 3 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have he := nonempty_exps hU
  refine ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr ?_).symm
  intro h3
  rw [geoS_alt] at h3
  have hM : 3 ∣ 3 ^ qExp U := dvd_pow_self 3 (by omega)
  have hD : 3 ∣ (2 ^ pExp U) ^ j := (Nat.dvd_add_left (Dvd.dvd.mul_right hM _)).mp h3
  rw [← pow_mul] at hD
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hD
  omega

/-! ### Hilfslemma: ggT unter Verschiebung um ein Vielfaches -/

theorem gcd_shift {S R N c t : ℕ} (hSR : S ∣ R) (hcop : Nat.Coprime S c)
    (h : R = N + c * t ∨ N = R + c * t) : Nat.gcd S N = Nat.gcd S t := by
  rcases h with rfl | rfl
  · apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      have g1 := Nat.gcd_dvd_left S N
      have gR : Nat.gcd S N ∣ N + c * t := dvd_trans g1 hSR
      have gct := (Nat.dvd_add_right (Nat.gcd_dvd_right S N)).mp gR
      exact (Nat.Coprime.coprime_dvd_left g1 hcop).dvd_of_dvd_mul_left gct
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      have g1 := Nat.gcd_dvd_left S t
      have gR : Nat.gcd S t ∣ N + c * t := dvd_trans g1 hSR
      exact (Nat.dvd_add_left (Dvd.dvd.mul_left (Nat.gcd_dvd_right S t) c)).mp gR
  · apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      have g1 := Nat.gcd_dvd_left S (R + c * t)
      have gR : Nat.gcd S (R + c * t) ∣ R := dvd_trans g1 hSR
      have gct := (Nat.dvd_add_right gR).mp (Nat.gcd_dvd_right S (R + c * t))
      exact (Nat.Coprime.coprime_dvd_left g1 hcop).dvd_of_dvd_mul_left gct
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      have g1 := Nat.gcd_dvd_left S t
      exact dvd_add (dvd_trans g1 hSR) (Dvd.dvd.mul_left (Nat.gcd_dvd_right S t) c)

/-! ### Lokale Differenzformel -/

theorem local_identity (P X Y Q : List Bool) (hp : pExp X = pExp Y) (hq : qExp X = qExp Y) :
    Nw (P ++ X ++ Q) + 2 ^ pExp P * 3 ^ qExp Q * Nw Y =
      Nw (P ++ Y ++ Q) + 2 ^ pExp P * 3 ^ qExp Q * Nw X := by
  rw [numerator_append (P ++ X) Q, numerator_append P X, numerator_append (P ++ Y) Q,
    numerator_append P Y, pExp_append P X, pExp_append P Y, hp, hq]
  ring

/-! ### LE-1 -/

theorem local_gcd (U P X Y Q : List Bool) (k : ℕ) (hU : U ≠ []) (hk : 1 ≤ k)
    (hsplit : wpow U k = P ++ X ++ Q) (hp : pExp X = pExp Y) (hq : qExp X = qExp Y) :
    Nat.gcd (geoS (3 ^ qExp U) (2 ^ pExp U) k) (Nw (P ++ Y ++ Q)) =
      Nat.gcd (geoS (3 ^ qExp U) (2 ^ pExp U) k) (Nat.dist (Nw X) (Nw Y)) := by
  have href : Nw (P ++ X ++ Q) = Nw U * geoS (3 ^ qExp U) (2 ^ pExp U) k := by
    rw [← hsplit, wpow_Nw]
  have hSR : geoS (3 ^ qExp U) (2 ^ pExp U) k ∣ Nw (P ++ X ++ Q) :=
    ⟨Nw U, by rw [href, mul_comm]⟩
  have hcop : Nat.Coprime (geoS (3 ^ qExp U) (2 ^ pExp U) k) (2 ^ pExp P * 3 ^ qExp Q) :=
    Nat.Coprime.mul_right ((geoS_cop2 hU hk).pow_right _) ((geoS_cop3 hU hk).pow_right _)
  have hid := local_identity P X Y Q hp hq
  apply gcd_shift hSR hcop
  rcases le_total (Nw Y) (Nw X) with hle | hle
  · obtain ⟨t, ht⟩ : ∃ t, Nw X = Nw Y + t := ⟨Nw X - Nw Y, by omega⟩
    have hδ : Nat.dist (Nw X) (Nw Y) = t := by
      unfold Nat.dist
      omega
    rw [hδ]
    left
    rw [ht] at hid
    linarith
  · obtain ⟨t, ht⟩ : ∃ t, Nw Y = Nw X + t := ⟨Nw Y - Nw X, by omega⟩
    have hδ : Nat.dist (Nw X) (Nw Y) = t := by
      unfold Nat.dist
      omega
    rw [hδ]
    right
    rw [ht] at hid
    linarith

/-! ### LE-2 -/

theorem local_no_cycle (U P X Y Q : List Bool) (k : ℕ) (hU : U ≠ []) (hk : 1 ≤ k)
    (hsplit : wpow U k = P ++ X ++ Q) (hp : pExp X = pExp Y) (hq : qExp X = qExp Y)
    (hnd : ¬ geoS (3 ^ qExp U) (2 ^ pExp U) k ∣ Nat.dist (Nw X) (Nw Y)) (r s : ℕ) :
    ¬ Trace ((P ++ Y ++ Q).rotate r) s s := by
  intro h
  rw [List.rotate_eq_drop_append_take_mod] at h
  obtain ⟨y, hy⟩ := trace_rotate h
  rw [List.take_append_drop] at hy
  have hdvd := closed_trace_dvd hy
  have hpw : pExp (P ++ Y ++ Q) = pExp U * k := by
    rw [show pExp (P ++ Y ++ Q) = pExp (P ++ X ++ Q) by simp only [pExp_append, hp],
      ← hsplit, pExp_wpow]
  have hqw : qExp (P ++ Y ++ Q) = qExp U * k := by
    rw [show qExp (P ++ Y ++ Q) = qExp (P ++ X ++ Q) by simp only [qExp_append, hq],
      ← hsplit, qExp_wpow]
  have hS : ((geoS (3 ^ qExp U) (2 ^ pExp U) k : ℕ) : ℤ) ∣
      (2 : ℤ) ^ pExp (P ++ Y ++ Q) - 3 ^ qExp (P ++ Y ++ Q) := by
    rw [hpw, hqw, pow_mul, pow_mul]
    have hf := geoS_factor (3 ^ qExp U) (2 ^ pExp U) k
    push_cast at hf
    exact ⟨(2 : ℤ) ^ pExp U - 3 ^ qExp U, by rw [hf]; ring⟩
  have hSN : geoS (3 ^ qExp U) (2 ^ pExp U) k ∣ Nw (P ++ Y ++ Q) :=
    Int.natCast_dvd_natCast.mp (dvd_trans hS hdvd)
  have hg := local_gcd U P X Y Q k hU hk hsplit hp hq
  rw [Nat.gcd_eq_left hSN] at hg
  apply hnd
  rw [hg]
  exact Nat.gcd_dvd_right _ _

/-! ### LE-3: die Ersetzung AAB → BAA -/

/-- w = (ABVB)(AAVA)(ABVA)^j, also k = j + 2. -/
def le3Word (V : List Bool) (j : ℕ) : List Bool :=
  ([true, false] ++ V ++ [false]) ++ ([true, true] ++ V ++ [true]) ++
    wpow ([true, false] ++ V ++ [true]) j

theorem le3_split (V : List Bool) (j : ℕ) :
    wpow ([true, false] ++ V ++ [true]) (j + 2) =
      ([true, false] ++ V) ++ [true, true, false] ++
        (V ++ [true] ++ wpow ([true, false] ++ V ++ [true]) j) := by
  rw [show j + 2 = j + 1 + 1 from rfl, wpow_succ, wpow_succ]
  simp

theorem le3_word (V : List Bool) (j : ℕ) :
    ([true, false] ++ V) ++ [false, true, true] ++
        (V ++ [true] ++ wpow ([true, false] ++ V ++ [true]) j) = le3Word V j := by
  simp [le3Word]

theorem geoS_ge (M D j : ℕ) (hM : 1 ≤ M) : D ≤ geoS M D (j + 2) := by
  have h1 : 1 ≤ geoS M D (j + 1) := by
    change 1 ≤ M ^ j + D * geoS M D j
    exact le_trans (Nat.one_le_pow j M hM) (Nat.le_add_right _ _)
  change D ≤ M ^ (j + 1) + D * geoS M D (j + 1)
  exact le_trans (Nat.le_mul_of_pos_right D h1) (Nat.le_add_left _ _)

theorem le3_U_ne (V : List Bool) : [true, false] ++ V ++ [true] ≠ [] := by simp

theorem le3_gcd (V : List Bool) (j : ℕ) :
    Nat.gcd (geoS (3 ^ qExp ([true, false] ++ V ++ [true]))
        (2 ^ pExp ([true, false] ++ V ++ [true])) (j + 2)) (Nw (le3Word V j)) =
      Nat.gcd (geoS (3 ^ qExp ([true, false] ++ V ++ [true]))
        (2 ^ pExp ([true, false] ++ V ++ [true])) (j + 2)) 7 := by
  have h := local_gcd ([true, false] ++ V ++ [true]) ([true, false] ++ V) [true, true, false]
    [false, true, true] (V ++ [true] ++ wpow ([true, false] ++ V ++ [true]) j) (j + 2)
    (le3_U_ne V) (by omega) (le3_split V j) rfl rfl
  rw [le3_word] at h
  rw [h, show Nat.dist (Nw [true, true, false]) (Nw [false, true, true]) = 7 from rfl]

/-- Familienkorollar: Keine Rotation von (ABVB)(AAVA)(ABVA)^j ist ein H-Zyklus. -/
theorem no_le3_cycle (V : List Bool) (j r s : ℕ) : ¬ Trace ((le3Word V j).rotate r) s s := by
  have hpU : 7 ≤ pExp ([true, false] ++ V ++ [true]) := by
    simp only [pExp_append, pExp]
    omega
  have hD : 128 ≤ 2 ^ pExp ([true, false] ++ V ++ [true]) :=
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ pExp ([true, false] ++ V ++ [true]) := Nat.pow_le_pow_right (by norm_num) hpU
  have hnd : ¬ geoS (3 ^ qExp ([true, false] ++ V ++ [true]))
      (2 ^ pExp ([true, false] ++ V ++ [true])) (j + 2) ∣
        Nat.dist (Nw [true, true, false]) (Nw [false, true, true]) := by
    rw [show Nat.dist (Nw [true, true, false]) (Nw [false, true, true]) = 7 from rfl]
    intro hdv
    have h1 := Nat.le_of_dvd (by norm_num) hdv
    have h2 := geoS_ge (3 ^ qExp ([true, false] ++ V ++ [true]))
      (2 ^ pExp ([true, false] ++ V ++ [true])) j (Nat.one_le_pow _ _ (by norm_num))
    omega
  have h := local_no_cycle ([true, false] ++ V ++ [true]) ([true, false] ++ V)
    [true, true, false] [false, true, true]
    (V ++ [true] ++ wpow ([true, false] ++ V ++ [true]) j) (j + 2)
    (le3_U_ne V) (by omega) (le3_split V j) rfl rfl hnd r s
  rwa [le3_word] at h

end Collatz414
