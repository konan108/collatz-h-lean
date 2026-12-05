module

public import Mathlib
public import Collatz.RhinCycle
public import Collatz.StairSum
public import Collatz.BlockSwap

set_option linter.style.header false

/-!
# Die Evertse-Route (Abschnitt 5 des Papers rStation collatz_300)

Evertses Satz über Summen von S-Einheiten wird nicht bewiesen, sondern als Hypothese
`EvertsePos d η c` eingeführt (eine Folgerung von Evertse 1984, Theorem 2, (14), für
Listen positiver ganzer Zahlen mit S = {∞, 2, 3}, T = {2}; statt des Eintrags mit
maximalem 2-adischem Betrag darf ein beliebiger Eintrag `z` stehen, was die rechte Seite
nur vergrößert).

* `rough_unit`, `rough_three_mul_le`: Rough-Anteil von 2^a·3^b ist 1, von 3^q·x höchstens x.
* `evertse_trace` (Prop. 5.2): Aus `EvertsePos (b+1) η c` folgt für jede H-Spur w von x
  nach y, die mit B beginnt und b B-Schritte hat,
  c·(2^p·y)^(−η) ≤ x·2^(−(p + v₂(y))).
* `cycle_bound_of_evertseH` (Prop. 5.3): Gilt die H-Ungleichung mit Konstante C·2^(−λ b)
  (`EvertseH η λ C`, 0 ≤ λ), so erfüllt jeder positive Zyklus unter `RhinBound`
  log₂ C + ((1 − η) − λ(2 − δ)/δ)·p ≤ (1 + η)·log₂(b·(1 + p^13,3)/9),  δ = log₂ 3.
* `evertsePos_chain_bound` (Prop. 5.4(1)): Aus `EvertsePos (4t+1) η c` folgt
  c ≤ 2^(−(1 − η)·24t), über die Kette zu 2^24 − 1 = 3^2 + 2·3^11 + 2^11·3^5 + 2^16·3^5.

Keine Axiome außer den Standardaxiomen, kein sorry.
-/

@[expose] public section

namespace Collatz414

/-! ### Rough-Anteil -/

/-- Rough-Anteil: n ohne seine Primfaktoren 2 und 3. -/
noncomputable def rough (n : ℕ) : ℕ := n / (2 ^ multiplicity 2 n * 3 ^ multiplicity 3 n)

theorem multiplicity_two_three_pow (k : ℕ) : multiplicity 2 (3 ^ k) = 0 := by
  apply multiplicity_eq_zero_of_not_dvd
  intro h
  have h2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h
  norm_num at h2

theorem multiplicity_three_two_pow (k : ℕ) : multiplicity 3 (2 ^ k) = 0 := by
  apply multiplicity_eq_zero_of_not_dvd
  intro h
  have h3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
  norm_num at h3

theorem rough_unit (a b : ℕ) : rough (2 ^ a * 3 ^ b) = 1 := by
  have h2 : multiplicity 2 (2 ^ a * 3 ^ b) = a := by
    rw [Nat.multiplicity_mul (p := 2) (pow_ne_zero a two_ne_zero) (pow_ne_zero b three_ne_zero),
      Nat.multiplicity_prime_pow, multiplicity_two_three_pow, add_zero]
  have h3 : multiplicity 3 (2 ^ a * 3 ^ b) = b := by
    rw [Nat.multiplicity_mul (p := 3) (pow_ne_zero a two_ne_zero) (pow_ne_zero b three_ne_zero),
      Nat.multiplicity_prime_pow, multiplicity_three_two_pow, zero_add]
  unfold rough
  rw [h2, h3, Nat.div_self (by positivity)]

theorem rough_three_mul_le (q x : ℕ) (hx : 0 < x) : rough (3 ^ q * x) ≤ x := by
  have hq : q ≤ multiplicity 3 (3 ^ q * x) := by
    rw [Nat.multiplicity_mul (p := 3) (pow_ne_zero q three_ne_zero) hx.ne',
      Nat.multiplicity_prime_pow]
    omega
  have hD : 3 ^ q ≤ 2 ^ multiplicity 2 (3 ^ q * x) * 3 ^ multiplicity 3 (3 ^ q * x) := by
    calc 3 ^ q ≤ 3 ^ multiplicity 3 (3 ^ q * x) := Nat.pow_le_pow_right (by norm_num) hq
      _ ≤ 2 ^ multiplicity 2 (3 ^ q * x) * 3 ^ multiplicity 3 (3 ^ q * x) :=
        Nat.le_mul_of_pos_left _ (by positivity)
  have hmul : rough (3 ^ q * x) * (2 ^ multiplicity 2 (3 ^ q * x) * 3 ^ multiplicity 3 (3 ^ q * x))
      ≤ 3 ^ q * x := Nat.div_mul_le_self _ _
  have key : rough (3 ^ q * x) * 3 ^ q ≤ x * 3 ^ q := by
    calc rough (3 ^ q * x) * 3 ^ q
        ≤ rough (3 ^ q * x) * (2 ^ multiplicity 2 (3 ^ q * x) * 3 ^ multiplicity 3 (3 ^ q * x)) :=
          Nat.mul_le_mul_left _ hD
      _ ≤ 3 ^ q * x := hmul
      _ = x * 3 ^ q := by ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

theorem foldr_max_le_sum : ∀ l : List ℕ, l.foldr max 0 ≤ l.sum
  | [] => le_rfl
  | a :: l => by
    simp only [List.foldr_cons, List.sum_cons]
    exact max_le (Nat.le_add_right _ _) ((foldr_max_le_sum l).trans (Nat.le_add_left _ _))

/-! ### Evertse-Hypothese für positive Listen -/

/-- Folgerung aus Evertse 1984, Theorem 2, (14) (S = {∞,2,3}, T = {2}) für Listen positiver
ganzer Zahlen der Länge d: für jeden Eintrag z gilt
c·(max X)^(−η) ≤ (∏ rough X_j)·2^(v₂(z) − v₂(ΣX)). -/
def EvertsePos (d : ℕ) (η c : ℝ) : Prop :=
  ∀ X : List ℕ, X.length = d → (∀ x ∈ X, 0 < x) → ∀ z ∈ X,
    c * ((X.foldr max 0 : ℕ) : ℝ) ^ (-η) ≤
      ((X.map rough).prod : ℝ) * (2:ℝ) ^ ((multiplicity 2 z : ℝ) - (multiplicity 2 X.sum : ℝ))

/-! ### Prop. 5.2: Evertse auf Vorwärtsspuren -/

/-- Die Summanden der Treppensumme: ein Term 2^x·3^(qExp Rest) je B-Schritt. -/
def stairTerms : ℕ → List Bool → List ℕ
  | _, [] => []
  | x, true :: w => stairTerms (x + 2) w
  | x, false :: w => 2 ^ x * 3 ^ qExp w :: stairTerms (x + 3) w

theorem stairTerms_sum (w : List Bool) : ∀ x, (stairTerms x w).sum = stair x w := by
  induction w with
  | nil => intro x; rfl
  | cons c w ih => intro x; cases c <;> simp [stairTerms, stair, ih]

theorem stairTerms_length (w : List Bool) : ∀ x, (stairTerms x w).length = w.count false := by
  induction w with
  | nil => intro x; rfl
  | cons c w ih => intro x; cases c <;> simp [stairTerms, ih]

theorem stairTerms_unit (w : List Bool) :
    ∀ x, ∀ z ∈ stairTerms x w, ∃ a b, z = 2 ^ a * 3 ^ b := by
  induction w with
  | nil => intro x z hz; simp [stairTerms] at hz
  | cons c w ih =>
    intro x z hz
    cases c with
    | true => exact ih (x + 2) z hz
    | false =>
      simp only [stairTerms, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨x, qExp w, rfl⟩
      · exact ih (x + 3) z hz

theorem rpow_neg_anti {M Y η : ℝ} (hM : 0 < M) (hMY : M ≤ Y) (hη : 0 ≤ η) :
    Y ^ (-η) ≤ M ^ (-η) := by
  have hY : 0 < Y := lt_of_lt_of_le hM hMY
  rw [Real.rpow_neg hY.le, Real.rpow_neg hM.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hM η) (Real.rpow_le_rpow hM.le hMY hη)

/-- Prop. 5.2: Evertse-Ungleichung auf einer H-Spur, die mit B beginnt. -/
theorem evertse_trace {η c : ℝ} (hη0 : 0 ≤ η) {w : List Bool} {x y : ℕ}
    (hw : w.head? = some false) (hx : 0 < x) (h : Trace w x y)
    (hE : EvertsePos (w.count false + 1) η c) :
    c * ((2:ℝ) ^ pExp w * y) ^ (-η) ≤ (x:ℝ) * (2:ℝ) ^ (-((pExp w : ℝ) + multiplicity 2 y)) := by
  obtain ⟨w', rfl⟩ : ∃ w', w = false :: w' := by
    rcases w with _ | ⟨b, w'⟩
    · simp at hw
    · cases b with
      | true => simp at hw
      | false => exact ⟨w', rfl⟩
  have haff := trace_affine (false :: w') h
  have hNw : (stairTerms 0 (false :: w')).sum = Nw (false :: w') := by
    rw [stairTerms_sum, stair_eq]
    ring
  have h3x : 0 < 3 ^ qExp (false :: w') * x := by positivity
  have hy : 0 < y := by
    rcases Nat.eq_zero_or_pos y with hy0 | hy0
    · subst hy0
      simp only [mul_zero] at haff
      omega
    · exact hy0
  -- die Liste
  have hsum : (3 ^ qExp (false :: w') * x :: stairTerms 0 (false :: w')).sum
      = 2 ^ pExp (false :: w') * y := by
    rw [List.sum_cons, hNw, haff]
  have hlen : (3 ^ qExp (false :: w') * x :: stairTerms 0 (false :: w')).length
      = (false :: w').count false + 1 := by
    rw [List.length_cons, stairTerms_length]
  have hpos : ∀ z ∈ (3 ^ qExp (false :: w') * x :: stairTerms 0 (false :: w')), 0 < z := by
    intro z hz
    rw [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact h3x
    · obtain ⟨a, b, rfl⟩ := stairTerms_unit _ 0 z hz
      positivity
  have hz : 2 ^ 0 * 3 ^ qExp w' ∈ (3 ^ qExp (false :: w') * x :: stairTerms 0 (false :: w')) := by
    simp [stairTerms]
  have hvz : multiplicity 2 (2 ^ 0 * 3 ^ qExp w') = 0 := by
    rw [pow_zero, one_mul, multiplicity_two_three_pow]
  have hvs : multiplicity 2 (2 ^ pExp (false :: w') * y) = pExp (false :: w') + multiplicity 2 y := by
    rw [Nat.multiplicity_mul (p := 2) (pow_ne_zero _ two_ne_zero) hy.ne',
      Nat.multiplicity_prime_pow]
  have hprod : ((3 ^ qExp (false :: w') * x :: stairTerms 0 (false :: w')).map rough).prod
      ≤ x := by
    rw [List.map_cons, List.prod_cons]
    have h1 : ((stairTerms 0 (false :: w')).map rough).prod = 1 := by
      apply List.prod_eq_one
      intro r hr
      rw [List.mem_map] at hr
      obtain ⟨z, hz', rfl⟩ := hr
      obtain ⟨a, b, rfl⟩ := stairTerms_unit _ 0 z hz'
      exact rough_unit a b
    rw [h1, mul_one]
    exact rough_three_mul_le _ x hx
  -- Maximum
  set M := (3 ^ qExp (false :: w') * x :: stairTerms 0 (false :: w')).foldr max 0 with hMdef
  have hMle : M ≤ 2 ^ pExp (false :: w') * y := by
    rw [hMdef, ← hsum]
    exact foldr_max_le_sum _
  have hMpos : 0 < M := by
    rw [hMdef, List.foldr_cons]
    exact lt_of_lt_of_le h3x (le_max_left _ _)
  have hEv := hE _ hlen hpos _ hz
  rw [hvz, hsum, hvs] at hEv
  -- reelle Abschätzung
  have hMr : (0:ℝ) < M := by exact_mod_cast hMpos
  have hMYr : (M:ℝ) ≤ (2:ℝ) ^ pExp (false :: w') * y := by exact_mod_cast hMle
  have hprodr : (((3 ^ qExp (false :: w') * x :: stairTerms 0 (false :: w')).map rough).prod : ℝ)
      ≤ x := by exact_mod_cast hprod
  have hexp : (2:ℝ) ^ (((0:ℕ):ℝ) - ((pExp (false :: w') + multiplicity 2 y : ℕ) : ℝ))
      = (2:ℝ) ^ (-((pExp (false :: w') : ℝ) + multiplicity 2 y)) := by
    congr 1
    push_cast
    ring
  rw [hexp] at hEv
  have h2pos : (0:ℝ) < (2:ℝ) ^ (-((pExp (false :: w') : ℝ) + multiplicity 2 y)) := by
    positivity
  rcases le_or_gt 0 c with hc | hc
  · calc c * ((2:ℝ) ^ pExp (false :: w') * y) ^ (-η)
        ≤ c * (M:ℝ) ^ (-η) := mul_le_mul_of_nonneg_left (rpow_neg_anti hMr hMYr hη0) hc
      _ ≤ _ := hEv
      _ ≤ (x:ℝ) * (2:ℝ) ^ (-((pExp (false :: w') : ℝ) + multiplicity 2 y)) :=
          mul_le_mul_of_nonneg_right hprodr h2pos.le
  · have hYpos : (0:ℝ) < (2:ℝ) ^ pExp (false :: w') * y := lt_of_lt_of_le hMr hMYr
    have h1 : c * ((2:ℝ) ^ pExp (false :: w') * y) ^ (-η) < 0 :=
      mul_neg_of_neg_of_pos hc (Real.rpow_pos_of_pos hYpos _)
    have h2 : (0:ℝ) ≤ (x:ℝ) * (2:ℝ) ^ (-((pExp (false :: w') : ℝ) + multiplicity 2 y)) := by
      positivity
    linarith

/-! ### Prop. 5.3: hinreichende Schwelle -/

/-- Effektive Evertse-Ungleichung auf H-Spuren mit Konstante C·2^(−λ·b), b = Zahl der
B-Schritte (Hypothese von Prop. 5.3). -/
def EvertseH (η lam C : ℝ) : Prop :=
  ∀ (w : List Bool) (x y : ℕ), w.head? = some false → 0 < x → Trace w x y →
    C * (2:ℝ) ^ (-(lam * (w.count false : ℝ))) * ((2:ℝ) ^ pExp w * y) ^ (-η) ≤
      (x:ℝ) * (2:ℝ) ^ (-((pExp w : ℝ) + multiplicity 2 y))

/-- Prop. 5.3 (Lean-Form): unter `RhinBound` und `EvertseH η λ C` mit 0 ≤ λ erfüllt jeder
positive Zyklus, dargestellt ab seinem Minimum s, die Längenschranke
log₂ C + ((1 − η) − λ(2 − δ)/δ)·p ≤ (1 + η)·log₂(b·(1 + p^13,3)/9), δ = log₂ 3. -/
theorem cycle_bound_of_evertseH (hR : RhinBound) {η lam C : ℝ} (hη0 : 0 ≤ η)
    (hlam : 0 ≤ lam) (hC : 0 < C) (hE : EvertseH η lam C) (w : List Bool) {s : ℕ}
    (hs : 1 ≤ s) (h : Trace w s s) (hB : false ∈ w)
    (hmin : ∀ (w₁ w₂ : List Bool) (z : ℕ), w₁ ++ w₂ = w → Trace w₁ s z → s ≤ z) :
    Real.logb 2 C + ((1 - η) - lam * (2 - Real.logb 2 3) / Real.logb 2 3) * (pExp w : ℝ) ≤
      (1 + η) * Real.logb 2 ((w.count false : ℝ) * (1 + (pExp w : ℝ) ^ (133 / 10 : ℝ)) / 9) := by
  -- das Wort beginnt mit B
  have hhead : w.head? = some false := by
    rcases w with _ | ⟨c, w'⟩
    · simp at hB
    · cases c with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨u, hu, -⟩ := h
        have hle := hmin [true] w' u rfl (trace_single.mpr hu)
        simp only [step, A] at hu
        omega
  have hineq := hE w s s hhead (by omega) h
  -- Bezeichnungen
  set P : ℝ := (pExp w : ℝ) with hP
  set b : ℝ := (w.count false : ℝ) with hb
  set S : ℝ := (s : ℝ) with hS
  set v : ℝ := (multiplicity 2 s : ℝ) with hv
  set δ : ℝ := Real.logb 2 3 with hδ
  have hSpos : 0 < S := by rw [hS]; exact_mod_cast (show 0 < s by omega)
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have h2P : (2:ℝ) ^ pExp w = (2:ℝ) ^ P := by rw [hP, Real.rpow_natCast]
  rw [h2P] at hineq
  have hYpos : 0 < (2:ℝ) ^ P * S := mul_pos (Real.rpow_pos_of_pos two_pos _) hSpos
  -- Logarithmen beider Seiten
  have hLpos : 0 < C * (2:ℝ) ^ (-(lam * b)) * ((2:ℝ) ^ P * S) ^ (-η) :=
    mul_pos (mul_pos hC (Real.rpow_pos_of_pos two_pos _)) (Real.rpow_pos_of_pos hYpos _)
  have hRpos : 0 < S * (2:ℝ) ^ (-(P + v)) := mul_pos hSpos (Real.rpow_pos_of_pos two_pos _)
  have hlog := (Real.logb_le_logb one_lt_two hLpos hRpos).mpr hineq
  have hL : Real.logb 2 (C * (2:ℝ) ^ (-(lam * b)) * ((2:ℝ) ^ P * S) ^ (-η))
      = Real.logb 2 C - lam * b - η * P - η * Real.logb 2 S := by
    rw [Real.logb_mul (mul_pos hC (Real.rpow_pos_of_pos two_pos _)).ne'
        (Real.rpow_pos_of_pos hYpos _).ne',
      Real.logb_mul hC.ne' (Real.rpow_pos_of_pos two_pos _).ne',
      Real.logb_rpow two_pos (by norm_num), Real.logb_rpow_eq_mul_logb_of_pos hYpos,
      Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' hSpos.ne',
      Real.logb_rpow two_pos (by norm_num)]
    ring
  have hRl : Real.logb 2 (S * (2:ℝ) ^ (-(P + v))) = Real.logb 2 S - P - v := by
    rw [Real.logb_mul hSpos.ne' (Real.rpow_pos_of_pos two_pos _).ne',
      Real.logb_rpow two_pos (by norm_num)]
    ring
  rw [hL, hRl] at hlog
  -- 3^q < 2^p, also b·δ < P·(2 − δ)
  have hgap := (closed_gap_pos h hB).1
  have hpc := pExp_count w
  have hqc := qExp_count w
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hql : (qExp w : ℝ) * Real.log 3 < (pExp w : ℝ) * Real.log 2 := by
    have h1 : ((3:ℕ) ^ qExp w : ℝ) < ((2:ℕ) ^ pExp w : ℝ) := by exact_mod_cast hgap
    have h2 := Real.log_lt_log (by positivity) h1
    push_cast at h2
    rw [Real.log_pow, Real.log_pow] at h2
    exact h2
  have hδdef : δ = Real.log 3 / Real.log 2 := rfl
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  have hqδ : (qExp w : ℝ) * δ < P := by
    rw [hδdef, hP]
    have : (qExp w : ℝ) * (Real.log 3 / Real.log 2) * Real.log 2 = (qExp w : ℝ) * Real.log 3 := by
      rw [mul_assoc, div_mul_cancel₀ _ hlog2.ne']
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_le_mul_of_nonneg_right hcon hlog2.le
    linarith
  have hbq : b = 2 * (qExp w : ℝ) - P := by
    rw [hb, hP]
    have : (w.count false : ℝ) + (pExp w : ℝ) = 2 * (qExp w : ℝ) := by
      have hn : w.count false + pExp w = 2 * qExp w := by omega
      exact_mod_cast hn
    linarith
  have hbδ : b * δ ≤ (2 - δ) * P := by
    rw [hbq]
    nlinarith [hqδ, hδpos]
  have hb' : b ≤ (2 - δ) / δ * P := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδpos]
    linarith
  have hlamb : lam * b ≤ lam * (2 - δ) / δ * P := by
    have := mul_le_mul_of_nonneg_left hb' hlam
    calc lam * b ≤ lam * ((2 - δ) / δ * P) := this
      _ = lam * (2 - δ) / δ * P := by ring
  -- obere Schranke aus Rhin
  have hrhin := cycle_min_rhin hR w hs h hB hmin
  set U : ℝ := b * (1 + P ^ (133 / 10 : ℝ)) / 9 with hU
  have hSU : S ≤ U := by
    rw [hU, le_div_iff₀ (by norm_num : (0:ℝ) < 9)]
    rw [hS, hb, hP]
    linarith
  have hlogSU : Real.logb 2 S ≤ Real.logb 2 U := Real.logb_le_logb_of_le one_lt_two hSpos hSU
  have hηS : η * Real.logb 2 S ≤ η * Real.logb 2 U := mul_le_mul_of_nonneg_left hlogSU hη0
  have G : Real.logb 2 C + P - η * P - lam * (2 - δ) / δ * P
      ≤ Real.logb 2 U + η * Real.logb 2 U := by
    linarith
  calc Real.logb 2 C + ((1 - η) - lam * (2 - δ) / δ) * P
      = Real.logb 2 C + P - η * P - lam * (2 - δ) / δ * P := by ring
    _ ≤ Real.logb 2 U + η * Real.logb 2 U := G
    _ = (1 + η) * Real.logb 2 U := by ring

/-! ### Prop. 5.4(1): die universelle Konstante -/

/-- Vier {2,3}-Einheiten mit Summe 2^24 − 1. -/
def unitsU : List ℕ := [3 ^ 2, 2 * 3 ^ 11, 2 ^ 11 * 3 ^ 5, 2 ^ 16 * 3 ^ 5]

theorem unitsU_sum : unitsU.sum + 1 = 2 ^ 24 := by
  norm_num [unitsU]

/-- Kette: t Kopien der vier Einheiten, skaliert mit 2^(24 s), s < t. -/
def evChain : ℕ → List ℕ
  | 0 => []
  | t + 1 => evChain t ++ unitsU.map (· * 2 ^ (24 * t))

theorem chain_length (t : ℕ) : (evChain t).length = 4 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [evChain, List.length_append, List.length_map, ih, unitsU, List.length_cons,
      List.length_nil]
    omega

theorem chain_sum (t : ℕ) : 1 + (evChain t).sum = 2 ^ (24 * t) := by
  induction t with
  | zero => simp [evChain]
  | succ t ih =>
    simp only [evChain, List.sum_append, unitsU, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    rw [show 24 * (t + 1) = 24 * t + 24 by ring, pow_add]
    generalize 2 ^ (24 * t) = Q at ih ⊢
    generalize (evChain t).sum = T at ih ⊢
    norm_num
    omega

theorem chain_unit (t : ℕ) : ∀ x ∈ evChain t, ∃ a b, x = 2 ^ a * 3 ^ b := by
  induction t with
  | zero => intro x hx; simp [evChain] at hx
  | succ t ih =>
    intro x hx
    simp [evChain, unitsU] at hx
    rcases hx with hx | hx | hx | hx | hx
    · exact ih x hx
    · exact ⟨24 * t, 2, by rw [hx]; ring⟩
    · exact ⟨24 * t + 1, 11, by rw [hx]; ring⟩
    · exact ⟨24 * t + 11, 5, by rw [hx]; ring⟩
    · exact ⟨24 * t + 16, 5, by rw [hx]; ring⟩

/-- Prop. 5.4(1): Gilt die Evertse-Folgerung für positive Listen der Länge 4t + 1 mit
Konstante c, so ist c ≤ 2^(−(1 − η)·24t). -/
theorem evertsePos_chain_bound {η c : ℝ} (hη0 : 0 ≤ η) (t : ℕ)
    (hE : EvertsePos (4 * t + 1) η c) :
    c ≤ (2:ℝ) ^ (-((1 - η) * (24 * (t:ℝ)))) := by
  have hlen : (1 :: evChain t).length = 4 * t + 1 := by
    rw [List.length_cons, chain_length]
  have hpos : ∀ x ∈ (1 :: evChain t), 0 < x := by
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · norm_num
    · obtain ⟨a, b, rfl⟩ := chain_unit t x hx
      positivity
  have hsum : (1 :: evChain t).sum = 2 ^ (24 * t) := by
    rw [List.sum_cons]
    exact chain_sum t
  have hprod : ((1 :: evChain t).map rough).prod = 1 := by
    apply List.prod_eq_one
    intro r hr
    rw [List.mem_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simpa using rough_unit 0 0
    · obtain ⟨a, b, rfl⟩ := chain_unit t x hx
      exact rough_unit a b
  have h1 := hE _ hlen hpos 1 (List.mem_cons_self ..)
  have hvs : multiplicity 2 (1 :: evChain t).sum = 24 * t := by
    rw [hsum, Nat.multiplicity_prime_pow]
  have hv1 : multiplicity 2 1 = 0 := multiplicity_eq_zero_of_not_dvd (by norm_num)
  rw [hprod, hvs, hv1] at h1
  set M := (1 :: evChain t).foldr max 0 with hMdef
  have hM1 : 1 ≤ M := by
    rw [hMdef, List.foldr_cons]
    exact le_max_left _ _
  have hMle : M ≤ 2 ^ (24 * t) := by
    rw [hMdef, ← hsum]
    exact foldr_max_le_sum _
  have hMr : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hMler : (M:ℝ) ≤ (2:ℝ) ^ (24 * (t:ℝ)) := by
    rw [show (24 * (t:ℝ)) = ((24 * t : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast hMle
  have hE2 : (2:ℝ) ^ (((0:ℕ):ℝ) - ((24 * t : ℕ) : ℝ)) = (2:ℝ) ^ (-(24 * (t:ℝ))) := by
    congr 1
    push_cast
    ring
  simp only [Nat.cast_one, one_mul] at h1
  rw [hE2] at h1
  have hc : c = c * (M:ℝ) ^ (-η) * (M:ℝ) ^ η := by
    rw [mul_assoc, ← Real.rpow_add hMr, neg_add_cancel, Real.rpow_zero, mul_one]
  have hMη : (M:ℝ) ^ η ≤ ((2:ℝ) ^ (24 * (t:ℝ))) ^ η := Real.rpow_le_rpow hMr.le hMler hη0
  rw [← Real.rpow_mul (by norm_num)] at hMη
  calc c = c * (M:ℝ) ^ (-η) * (M:ℝ) ^ η := hc
    _ ≤ (2:ℝ) ^ (-(24 * (t:ℝ))) * (M:ℝ) ^ η :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hMr.le _)
    _ ≤ (2:ℝ) ^ (-(24 * (t:ℝ))) * (2:ℝ) ^ (24 * (t:ℝ) * η) :=
        mul_le_mul_of_nonneg_left hMη (Real.rpow_nonneg (by norm_num) _)
    _ = (2:ℝ) ^ (-((1 - η) * (24 * (t:ℝ)))) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        ring

end Collatz414
