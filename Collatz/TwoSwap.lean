module

public import Collatz.LocalSwap

set_option linter.style.header false

/-!
# Zwei lokale Ersetzungen in einem Potenzwort

U ≠ [], V₁, V₂ ≠ U mit denselben Exponenten wie U. Das Wort
W = V₁ ++ U^a ++ V₂ ++ U^b hat k = a + b + 2 Kopien, die zweite geänderte Kopie beginnt
im Abstand h = a + 1 (also 1 ≤ h < k, alle Abstände erfasst).
M = 3^q(U), D = 2^p(U), S_k = geoS M D k, δᵢ = N(Vᵢ) − N(U) (in ℤ).

* ZE-1 `suffix_val`: X ≠ Y gleicher Zusammensetzung ⇒ N(Y) − N(X) = 3^e·z mit 3 ∤ z und
  e < q(X) (e = q des längsten gemeinsamen Suffixes). Korollar `not_M_dvd`: M ∤ N(V) − N(U).
* ZE-2 `ts_diff`: N(W) − N(U^k) = M^b·E mit E = δ₁·M^(a+1) + δ₂·D^(a+1);
  `two_swap_gcd`: gcd(S_k, N(W)) = gcd(S_k, |E|); `tsE_ne_zero`: E ≠ 0.
* ZE-3 `no_two_swap_cycle`: Für k = a + b + 2 ≥ k₀ = 2·(|δ₁| + |δ₂| + 2) ist keine Rotation
  von W ein H-Zyklus, für alle Abstände, Rotationen und Startwerte.

Ohne EllisonBound und RhinBound.
-/

@[expose] public section

namespace Collatz414

/-! ### ZE-1: Dreierbewertung einer lokalen Zähleränderung -/

theorem pExp_eq_zero {Y : List Bool} (h : pExp Y = 0) : Y = [] := by
  cases Y with
  | nil => rfl
  | cons c Y' => cases c <;> simp only [pExp] at h <;> omega

theorem Nw_snoc_true (Z : List Bool) : Nw (Z ++ [true]) = 3 * Nw Z := by
  rw [numerator_append, show qExp [true] = 1 from rfl, show Nw [true] = 0 from rfl]
  ring

theorem Nw_snoc_false (Z : List Bool) : Nw (Z ++ [false]) = 9 * Nw Z + 2 ^ pExp Z := by
  rw [numerator_append, show qExp [false] = 2 from rfl, show Nw [false] = 1 from rfl]
  ring

theorem suffix_val (X : List Bool) : ∀ (Y : List Bool), X ≠ Y → pExp X = pExp Y →
    qExp X = qExp Y →
    ∃ e : ℕ, ∃ z : ℤ, ((Nw Y : ℤ) - Nw X) = 3 ^ e * z ∧ ¬ (3 : ℤ) ∣ z ∧ e < qExp X := by
  induction X using List.reverseRecOn with
  | nil =>
    intro Y hne hp _
    have h0 : pExp Y = 0 := by simpa [pExp] using hp.symm
    exact absurd (pExp_eq_zero h0).symm hne
  | append_singleton X0 c ih =>
    intro Y hne hp hq
    have hY : Y ≠ [] := by
      rintro rfl
      cases c <;> simp only [pExp_append, pExp] at hp <;> omega
    obtain ⟨Y0, d, rfl⟩ : ∃ Y0 d, Y = Y0 ++ [d] :=
      ⟨Y.dropLast, Y.getLast hY, (List.dropLast_append_getLast hY).symm⟩
    by_cases hcd : c = d
    · subst hcd
      have hne0 : X0 ≠ Y0 := by
        rintro rfl
        exact hne rfl
      have hp0 : pExp X0 = pExp Y0 := by
        simp only [pExp_append] at hp
        omega
      have hq0 : qExp X0 = qExp Y0 := by
        simp only [qExp_append] at hq
        omega
      obtain ⟨e, z, hz, h3, he⟩ := ih Y0 hne0 hp0 hq0
      refine ⟨e + qExp [c], z, ?_, h3, ?_⟩
      · rw [numerator_append X0 [c], numerator_append Y0 [c], hp0]
        push_cast
        rw [pow_add]
        linear_combination (3 : ℤ) ^ qExp [c] * hz
      · rw [qExp_append]
        omega
    · refine ⟨0, (Nw (Y0 ++ [d]) : ℤ) - Nw (X0 ++ [c]), by ring, ?_, ?_⟩
      · cases c <;> cases d
        · exact absurd rfl hcd
        · rw [Nw_snoc_true, Nw_snoc_false]
          push_cast
          intro h
          have h2 : (3 : ℤ) ∣ 2 ^ pExp X0 := by
            have e : (2 : ℤ) ^ pExp X0 =
                3 * Nw Y0 - 9 * Nw X0 - (3 * Nw Y0 - (9 * Nw X0 + 2 ^ pExp X0)) := by ring
            rw [e]
            exact dvd_sub (dvd_sub (dvd_mul_right 3 _)
              (Dvd.dvd.mul_right (by norm_num) _)) h
          have h3 := Int.prime_three.dvd_of_dvd_pow h2
          norm_num at h3
        · rw [Nw_snoc_false, Nw_snoc_true]
          push_cast
          intro h
          have h2 : (3 : ℤ) ∣ 2 ^ pExp Y0 := by
            have e : (2 : ℤ) ^ pExp Y0 =
                (9 * Nw Y0 + 2 ^ pExp Y0 - 3 * Nw X0) - 9 * Nw Y0 + 3 * Nw X0 := by ring
            rw [e]
            exact dvd_add (dvd_sub h (Dvd.dvd.mul_right (by norm_num) _)) (dvd_mul_right 3 _)
          have h3 := Int.prime_three.dvd_of_dvd_pow h2
          norm_num at h3
        · exact absurd rfl hcd
      · rw [qExp_append]
        cases c <;> simp only [qExp] <;> omega

/-- Korollar zu ZE-1: M = 3^q(U) teilt N(V) − N(U) nicht. -/
theorem not_M_dvd (U V : List Bool) (hne : V ≠ U) (hp : pExp V = pExp U)
    (hq : qExp V = qExp U) : ¬ (3 : ℤ) ^ qExp U ∣ ((Nw V : ℤ) - Nw U) := by
  intro h
  obtain ⟨e, z, hz, h3, he⟩ := suffix_val U V hne.symm hp.symm hq.symm
  rw [hz] at h
  have h2 : (3 : ℤ) ^ e * 3 ∣ 3 ^ e * z := by
    refine dvd_trans ?_ h
    rw [← pow_succ]
    exact pow_dvd_pow 3 he
  exact h3 ((mul_dvd_mul_iff_left (pow_ne_zero e (by norm_num))).mp h2)

/-! ### ZE-2: Differenzformel, ggT-Gleichheit, keine Auslöschung -/

/-- E = δ₁·M^(a+1) + δ₂·D^(a+1). -/
def tsE (U V1 V2 : List Bool) (a : ℕ) : ℤ :=
  ((Nw V1 : ℤ) - Nw U) * ((3 : ℤ) ^ qExp U) ^ (a + 1) +
    ((Nw V2 : ℤ) - Nw U) * ((2 : ℤ) ^ pExp U) ^ (a + 1)

theorem wpow_add (U : List Bool) (m n : ℕ) : wpow U (m + n) = wpow U m ++ wpow U n := by
  simp only [wpow, List.replicate_add, List.flatten_append]

theorem wpow_split (U : List Bool) (a b : ℕ) :
    wpow U (a + b + 2) = U ++ (wpow U a ++ (U ++ wpow U b)) := by
  rw [show a + b + 2 = (a + 1) + (b + 1) by ring, wpow_add, wpow_succ, wpow_succ]
  simp

theorem ts_diff (U V1 V2 : List Bool) (hp1 : pExp V1 = pExp U) (_hq1 : qExp V1 = qExp U)
    (hp2 : pExp V2 = pExp U) (hq2 : qExp V2 = qExp U) (a b : ℕ) :
    (Nw (V1 ++ wpow U a ++ V2 ++ wpow U b) : ℤ) - Nw (wpow U (a + b + 2)) =
      ((3 : ℤ) ^ qExp U) ^ b * tsE U V1 V2 a := by
  rw [wpow_split]
  simp only [List.append_assoc]
  rw [numerator_append V1 (wpow U a ++ (V2 ++ wpow U b)),
    numerator_append (wpow U a) (V2 ++ wpow U b), numerator_append V2 (wpow U b),
    numerator_append U (wpow U a ++ (U ++ wpow U b)),
    numerator_append (wpow U a) (U ++ wpow U b), numerator_append U (wpow U b)]
  simp only [qExp_append, qExp_wpow, pExp_wpow, hp1, hp2, hq2]
  unfold tsE
  push_cast
  ring

theorem gcd_shift_int {S N R n : ℕ} {E : ℤ} (hSR : S ∣ R) (hcop : Nat.Coprime S 3)
    (hrel : (N : ℤ) - R = (3 : ℤ) ^ n * E) : Nat.gcd S N = Nat.gcd S E.natAbs := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have g1 := Nat.gcd_dvd_left S N
    have gR : (Nat.gcd S N : ℤ) ∣ (R : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans g1 hSR)
    have gN : (Nat.gcd S N : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right S N)
    have gE3 : (Nat.gcd S N : ℤ) ∣ (3 : ℤ) ^ n * E := by
      rw [← hrel]
      exact dvd_sub gN gR
    have h3 : Nat.Coprime (Nat.gcd S N) 3 := Nat.Coprime.coprime_dvd_left g1 hcop
    have hc3 : IsCoprime (Nat.gcd S N : ℤ) ((3 : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr h3
    have hc : IsCoprime (Nat.gcd S N : ℤ) ((3 : ℤ) ^ n) := by
      have hc3' : IsCoprime (Nat.gcd S N : ℤ) (3 : ℤ) := by exact_mod_cast hc3
      exact hc3'.pow_right
    exact Int.natCast_dvd.mp (hc.dvd_of_dvd_mul_left gE3)
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have g1 := Nat.gcd_dvd_left S E.natAbs
    have gR : (Nat.gcd S E.natAbs : ℤ) ∣ (R : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_trans g1 hSR)
    have gE : (Nat.gcd S E.natAbs : ℤ) ∣ E := Int.natCast_dvd.mpr (Nat.gcd_dvd_right S E.natAbs)
    have gN : (Nat.gcd S E.natAbs : ℤ) ∣ (N : ℤ) := by
      have e : (N : ℤ) = R + 3 ^ n * E := by linarith
      rw [e]
      exact dvd_add gR (Dvd.dvd.mul_left gE _)
    exact Int.natCast_dvd_natCast.mp gN

theorem two_swap_gcd (U V1 V2 : List Bool) (hU : U ≠ [])
    (hp1 : pExp V1 = pExp U) (hq1 : qExp V1 = qExp U)
    (hp2 : pExp V2 = pExp U) (hq2 : qExp V2 = qExp U) (a b : ℕ) :
    Nat.gcd (geoS (3 ^ qExp U) (2 ^ pExp U) (a + b + 2)) (Nw (V1 ++ wpow U a ++ V2 ++ wpow U b)) =
      Nat.gcd (geoS (3 ^ qExp U) (2 ^ pExp U) (a + b + 2)) (tsE U V1 V2 a).natAbs := by
  refine gcd_shift_int (R := Nw (wpow U (a + b + 2))) (n := qExp U * b) ?_
    (geoS_cop3 hU (by omega)) ?_
  · exact ⟨Nw U, by rw [wpow_Nw, mul_comm]⟩
  · rw [ts_diff U V1 V2 hp1 hq1 hp2 hq2 a b, ← pow_mul]

theorem tsE_ne_zero (U V1 V2 : List Bool) (h2 : V2 ≠ U)
    (hp2 : pExp V2 = pExp U) (hq2 : qExp V2 = qExp U) (a : ℕ) : tsE U V1 V2 a ≠ 0 := by
  intro h0
  unfold tsE at h0
  have hdvd : (3 : ℤ) ^ qExp U ∣ ((Nw V2 : ℤ) - Nw U) * ((2 : ℤ) ^ pExp U) ^ (a + 1) :=
    ⟨-(((Nw V1 : ℤ) - Nw U) * ((3 : ℤ) ^ qExp U) ^ a), by linear_combination h0⟩
  have h32 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  have hMD : IsCoprime ((3 : ℤ) ^ qExp U) (((2 : ℤ) ^ pExp U) ^ (a + 1)) :=
    h32.pow_left.pow_right.pow_right
  exact not_M_dvd U V2 h2 hp2 hq2 (hMD.dvd_of_dvd_mul_right hdvd)

/-! ### ZE-3: Größenschranke und Zyklenausschluss -/

theorem lt_two_pow_ts (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

theorem geoS_ge_M (M D k : ℕ) : M ^ k ≤ geoS M D (k + 1) := by
  change M ^ k ≤ M ^ k + D * geoS M D k
  exact Nat.le_add_right _ _

theorem geoS_ge_D (M D k : ℕ) : D ^ k ≤ geoS M D (k + 1) := by
  rw [geoS_alt]
  exact Nat.le_add_right _ _

theorem ts_size (U V1 V2 : List Bool) (hU : U ≠ []) (a b : ℕ) (hab : a ≤ b)
    (hk : 2 * (((Nw V1 : ℤ) - Nw U).natAbs + ((Nw V2 : ℤ) - Nw U).natAbs + 2) ≤ a + b + 2) :
    (tsE U V1 V2 a).natAbs < geoS (3 ^ qExp U) (2 ^ pExp U) (a + b + 2) := by
  have he := nonempty_exps hU
  have hE : (tsE U V1 V2 a).natAbs ≤
      ((Nw V1 : ℤ) - Nw U).natAbs * (3 ^ qExp U) ^ (a + 1) +
        ((Nw V2 : ℤ) - Nw U).natAbs * (2 ^ pExp U) ^ (a + 1) := by
    unfold tsE
    refine le_trans (Int.natAbs_add_le _ _) (le_of_eq ?_)
    simp [Int.natAbs_mul, Int.natAbs_pow]
  obtain ⟨H, hMH, hDH, hH2, hSH⟩ : ∃ H, 3 ^ qExp U ≤ H ∧ 2 ^ pExp U ≤ H ∧ 2 ≤ H ∧
      H ^ (a + b + 1) ≤ geoS (3 ^ qExp U) (2 ^ pExp U) (a + b + 2) := by
    rcases le_total (3 ^ qExp U) (2 ^ pExp U) with h | h
    · refine ⟨2 ^ pExp U, h, le_rfl, ?_, geoS_ge_D _ _ _⟩
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ pExp U := Nat.pow_le_pow_right (by norm_num) (by omega)
    · refine ⟨3 ^ qExp U, le_rfl, h, ?_, geoS_ge_M _ _ _⟩
      calc 2 ≤ 3 ^ 1 := by norm_num
        _ ≤ 3 ^ qExp U := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb : ((Nw V1 : ℤ) - Nw U).natAbs + ((Nw V2 : ℤ) - Nw U).natAbs < b := by omega
  have hCH : ((Nw V1 : ℤ) - Nw U).natAbs + ((Nw V2 : ℤ) - Nw U).natAbs < H ^ b :=
    lt_of_lt_of_le (lt_trans hb (lt_two_pow_ts b)) (Nat.pow_le_pow_left hH2 b)
  have h1 : ((Nw V1 : ℤ) - Nw U).natAbs * (3 ^ qExp U) ^ (a + 1) +
      ((Nw V2 : ℤ) - Nw U).natAbs * (2 ^ pExp U) ^ (a + 1) ≤
        (((Nw V1 : ℤ) - Nw U).natAbs + ((Nw V2 : ℤ) - Nw U).natAbs) * H ^ (a + 1) := by
    have e1 := Nat.mul_le_mul_left ((Nw V1 : ℤ) - Nw U).natAbs (Nat.pow_le_pow_left hMH (a + 1))
    have e2 := Nat.mul_le_mul_left ((Nw V2 : ℤ) - Nw U).natAbs (Nat.pow_le_pow_left hDH (a + 1))
    rw [add_mul]
    exact Nat.add_le_add e1 e2
  have h2 : (((Nw V1 : ℤ) - Nw U).natAbs + ((Nw V2 : ℤ) - Nw U).natAbs) * H ^ (a + 1) <
      H ^ b * H ^ (a + 1) := Nat.mul_lt_mul_of_pos_right hCH (by positivity)
  have h3 : H ^ b * H ^ (a + 1) ≤ geoS (3 ^ qExp U) (2 ^ pExp U) (a + b + 2) := by
    rw [← pow_add, show b + (a + 1) = a + b + 1 by ring]
    exact hSH
  exact lt_of_le_of_lt (le_trans hE h1) (lt_of_lt_of_le h2 h3)

theorem no_two_swap_base (U V1 V2 : List Bool) (hU : U ≠ []) (h2 : V2 ≠ U)
    (hp1 : pExp V1 = pExp U) (hq1 : qExp V1 = qExp U)
    (hp2 : pExp V2 = pExp U) (hq2 : qExp V2 = qExp U) (a b : ℕ) (hab : a ≤ b)
    (hk : 2 * (((Nw V1 : ℤ) - Nw U).natAbs + ((Nw V2 : ℤ) - Nw U).natAbs + 2) ≤ a + b + 2)
    (s : ℕ) : ¬ Trace (V1 ++ wpow U a ++ V2 ++ wpow U b) s s := by
  intro h
  have hdvd := closed_trace_dvd h
  have hpw : pExp (V1 ++ wpow U a ++ V2 ++ wpow U b) = pExp U * (a + b + 2) := by
    simp only [pExp_append, pExp_wpow, hp1, hp2]
    ring
  have hqw : qExp (V1 ++ wpow U a ++ V2 ++ wpow U b) = qExp U * (a + b + 2) := by
    simp only [qExp_append, qExp_wpow, hq1, hq2]
    ring
  have hS : ((geoS (3 ^ qExp U) (2 ^ pExp U) (a + b + 2) : ℕ) : ℤ) ∣
      (2 : ℤ) ^ pExp (V1 ++ wpow U a ++ V2 ++ wpow U b) -
        3 ^ qExp (V1 ++ wpow U a ++ V2 ++ wpow U b) := by
    rw [hpw, hqw, pow_mul, pow_mul]
    have hf := geoS_factor (3 ^ qExp U) (2 ^ pExp U) (a + b + 2)
    push_cast at hf
    exact ⟨(2 : ℤ) ^ pExp U - 3 ^ qExp U, by rw [hf]; ring⟩
  have hSN := Int.natCast_dvd_natCast.mp (dvd_trans hS hdvd)
  have hg := two_swap_gcd U V1 V2 hU hp1 hq1 hp2 hq2 a b
  rw [Nat.gcd_eq_left hSN] at hg
  have hSE : geoS (3 ^ qExp U) (2 ^ pExp U) (a + b + 2) ∣ (tsE U V1 V2 a).natAbs := by
    rw [hg]
    exact Nat.gcd_dvd_right _ _
  have hpos : 0 < (tsE U V1 V2 a).natAbs := Int.natAbs_pos.mpr (tsE_ne_zero U V1 V2 h2 hp2 hq2 a)
  have hle := Nat.le_of_dvd hpos hSE
  have hlt := ts_size U V1 V2 hU a b hab hk
  omega

/-- Zwei Ersetzungen, alle Abstände: Für k = a + b + 2 ≥ 2·(|δ₁| + |δ₂| + 2) ist keine Rotation
von V₁ U^a V₂ U^b ein H-Zyklus. -/
theorem no_two_swap_cycle (U V1 V2 : List Bool) (hU : U ≠ []) (h1 : V1 ≠ U) (h2 : V2 ≠ U)
    (hp1 : pExp V1 = pExp U) (hq1 : qExp V1 = qExp U)
    (hp2 : pExp V2 = pExp U) (hq2 : qExp V2 = qExp U) (a b : ℕ)
    (hk : 2 * (((Nw V1 : ℤ) - Nw U).natAbs + ((Nw V2 : ℤ) - Nw U).natAbs + 2) ≤ a + b + 2)
    (r s : ℕ) : ¬ Trace ((V1 ++ wpow U a ++ V2 ++ wpow U b).rotate r) s s := by
  intro h
  rw [List.rotate_eq_drop_append_take_mod] at h
  obtain ⟨y, hy⟩ := trace_rotate h
  rw [List.take_append_drop] at hy
  rcases le_total a b with hab | hab
  · exact no_two_swap_base U V1 V2 hU h2 hp1 hq1 hp2 hq2 a b hab hk y hy
  · have hy' : Trace ((V1 ++ wpow U a) ++ (V2 ++ wpow U b)) y y := by
      simpa only [List.append_assoc] using hy
    obtain ⟨z, hz⟩ := trace_rotate hy'
    have hz' : Trace (V2 ++ wpow U b ++ V1 ++ wpow U a) z z := by
      simpa only [List.append_assoc] using hz
    exact no_two_swap_base U V2 V1 hU h1 hp2 hq2 hp1 hq1 b a hab (by omega) z hz'

end Collatz414
