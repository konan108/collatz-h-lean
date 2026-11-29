module

public import Collatz.NormalForm
public import Collatz.HMap

set_option linter.style.header false

/-!
# Kontextmasse R⁺ und Ausschluss einer U/V-Familie mit unbeschränkt vielen Laufpaaren (Issue #5)

Grundlage: Issue #3, Bericht §4 (`research/Z6_ISSUE3_BERICHT.md`, Stand 043da8c).
Ohne externe Lücken-, Mindestwert- oder Mismatch-Hypothese.

**AP1 · Kontextmasse.** In `ex l` ist jeder B-Lauf genau der B-Teil eines Blocks und jeder
A-Lauf hat Länge 1. Die beiden Kontexte A·B²·A (Block U) und A·B³·A (Block V) werden auf
Blockebene behandelt:
* `trace_Uh`: U von x nach y: 256·y = 3·(81x + 17); aus 3 ∣ x folgt x ≡ 63 (mod 768),
  d. h. x + 1 = 64u mit u ≡ 1 (mod 12); stets 3 ∣ y.
* `trace_Vh`: V: 2048·y = 3·(729x + 217); aus 3 ∣ x folgt x ≡ 2559 (mod 6144),
  d. h. x + 1 = 512u mit u ≡ 5 (mod 12).
* `blocks_of_trace`: Blockstartzustände z_i mit Produktformel
  2^p·y = 3^q·x·∏(1 + c_i/z_i), c = 17/81 (U), 217/729 (V).
* `lam_lt_mass`: 9Λ < Σ 9c_i/z_i.
* `block_states_injective`: Bei primitiver Blockliste sind die Blockstarts paarweise
  verschieden (Determiniertheit der legalen Zweige, Injektivität von `ex`).

**AP2 · Explizite Schranke.** `context_mass_bound`: Für jede primitive Blockliste und jeden
positiven geschlossenen Umlauf einer beliebigen Buchstabenrotation gilt
9Λ < 339/10000 + 29/10000·log(b/2), b = Zahl der B-Buchstaben. Erster Summand und
harmonischer Rest je Klasse getrennt (`progression_bound`, `sum_inv_le_progression`).

**AP3 · Familie.** α = log(256/243), β = log(9/8), j_n = ⌊(nα − log n/900)/β⌋.
`family_lambda_bounds`: log n/100 ≤ 9Λ < log n/100 + 9β.
`family_no_cycle`: Es gibt N, sodass für jede Primzahl n ≥ N jede Blockliste mit n Blöcken
und j_n V-Blöcken für jede Buchstabenrotation keinen positiven Zyklus trägt.
`family_nonvacuous`: Solche Listen existieren für beliebig große n; ihre Expansion hat genau
n A-Buchstaben, die einzeln stehen (n zyklische Laufpaare).

**AP4 · Trennung.** `family_beats_prefilters`: schließlich 9Λ < H(b) und 9Λ < R.
-/

@[expose] public section

namespace Collatz414

/-! ### Grundlagen: Determiniertheit, Positivität, `ex` -/

theorem cm_step_det {c c' : Bool} {x y y' : ℕ} (h : step c x y) (h' : step c' x y') :
    c = c' ∧ y = y' := by
  cases c <;> cases c'
  · have h1 : 8 * (y + 1) = 9 * (x + 1) := h
    have h2 : 8 * (y' + 1) = 9 * (x + 1) := h'
    exact ⟨rfl, by omega⟩
  · have h1 : 8 * (y + 1) = 9 * (x + 1) := h
    have h2 : 4 * y' = 3 * x := h'
    omega
  · have h1 : 4 * y = 3 * x := h
    have h2 : 8 * (y' + 1) = 9 * (x + 1) := h'
    omega
  · have h1 : 4 * y = 3 * x := h
    have h2 : 4 * y' = 3 * x := h'
    exact ⟨rfl, by omega⟩

theorem cm_trace_det : ∀ {u v : List Bool} {x y z : ℕ}, Trace u x y → Trace v x z →
    u.length = v.length → u = v ∧ y = z
  | [], [], x, y, z, hu, hv, _ => by
    have h1 : x = y := hu
    have h2 : x = z := hv
    exact ⟨rfl, by omega⟩
  | [], _ :: _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, _, h => by simp at h
  | c :: u, c' :: v, x, y, z, hu, hv, h => by
    obtain ⟨x1, h1, hu'⟩ := hu
    obtain ⟨x2, h2, hv'⟩ := hv
    obtain ⟨rfl, rfl⟩ := cm_step_det h1 h2
    obtain ⟨rfl, rfl⟩ := cm_trace_det hu' hv' (by simpa using h)
    exact ⟨rfl, rfl⟩

theorem cm_trace_pos : ∀ {w : List Bool} {x y : ℕ}, Trace w x y → 0 < x → 0 < y
  | [], x, y, h, hx => by
    have h1 : x = y := h
    omega
  | c :: w, x, y, h, hx => by
    obtain ⟨x1, h1, hw⟩ := h
    apply cm_trace_pos hw
    cases c
    · have : 8 * (x1 + 1) = 9 * (x + 1) := h1
      omega
    · have : 4 * x1 = 3 * x := h1
      omega

theorem ex_cons (c : Bool) (l : List Bool) : ex (c :: l) = (if c then Vh else Uh) ++ ex l := rfl

theorem ex_length (l : List Bool) : (ex l).length = 3 * l.length + l.count true := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases c <;> simp [ex_cons, Uh, Vh, ih] <;> omega

theorem ex_count_true (l : List Bool) : (ex l).count true = l.length := by
  induction l with
  | nil => rfl
  | cons c l ih => cases c <;> simp [ex_cons, Uh, Vh, ih]

theorem ex_count_false (l : List Bool) : (ex l).count false = 2 * l.length + l.count true := by
  induction l with
  | nil => rfl
  | cons c l ih => cases c <;> simp [ex_cons, Uh, Vh, ih] <;> omega

theorem ex_injective : ∀ {l l' : List Bool}, ex l = ex l' → l = l'
  | [], [], _ => rfl
  | [], c :: l', h => by cases c <;> simp [ex, Uh, Vh] at h
  | c :: l, [], h => by cases c <;> simp [ex, Uh, Vh] at h
  | c :: l, c' :: l', h => by
    rw [ex_cons, ex_cons] at h
    cases c <;> cases c'
    · rw [ex_injective (List.append_cancel_left h)]
    · exact absurd (congrArg (List.getD · 2 false) h) (by simp [Uh, Vh])
    · exact absurd (congrArg (List.getD · 2 false) h) (by simp [Uh, Vh])
    · rw [ex_injective (List.append_cancel_left h)]

/-! ### AP1: die beiden Kontexte auf Blockebene -/

theorem res_mod4 {d c u : ℕ} (k : ℕ) (hk : k % 4 = 1) (hd2 : d + 1 = k * u)
    (hc : 4 * c = 3 * d) : u % 4 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 1 := ⟨k / 4, by omega⟩
  have h1 : 4 * c + 3 = 3 * ((4 * m + 1) * u) := by rw [← hd2]; omega
  have h2 : 4 * c + 3 = 12 * (m * u) + 3 * u := by rw [h1]; ring
  generalize m * u = w at h2
  omega

theorem res_mod3 {x u : ℕ} (k : ℕ) (hu : x + 1 = k * u) (h3 : 3 ∣ x) : (k * u) % 3 = 1 := by
  omega

theorem res_combine {x u : ℕ} (M a r : ℕ) (hu : x + 1 = M * u) (hur : u = 12 * (u / 12) + r)
    (hxa : M * r = a + 1) : x = 12 * M * (u / 12) + a := by
  rw [hur] at hu
  nlinarith

theorem resU {x b c u : ℕ} (hb2 : b + 1 = 81 * u) (hc : 4 * c = 3 * b) (hu : x + 1 = 64 * u)
    (h3 : 3 ∣ x) : x % 768 = 63 := by
  have hu4 := res_mod4 81 (by norm_num) hb2 hc
  have hu3 := res_mod3 64 hu h3
  have hu12 : u % 12 = 1 := by clear hb2 hc hu h3; omega
  have hx := res_combine 64 63 1 hu (by clear hb2 hc hu h3 hu4 hu3; omega) (by norm_num)
  clear hb2 hc hu h3 hu4 hu3 hu12
  rw [hx]
  omega

theorem resV {x d c u : ℕ} (hd2 : d + 1 = 729 * u) (hc : 4 * c = 3 * d) (hu : x + 1 = 512 * u)
    (h3 : 3 ∣ x) : x % 6144 = 2559 := by
  have hu4 := res_mod4 729 (by norm_num) hd2 hc
  have hu3 := res_mod3 512 hu h3
  have hu12 : u % 12 = 5 := by clear hd2 hc hu h3; omega
  have hx := res_combine 512 2559 5 hu (by clear hd2 hc hu h3 hu4 hu3; omega) (by norm_num)
  clear hd2 hc hu h3 hu4 hu3 hu12
  rw [hx]
  omega

theorem trace_Uh {x y : ℕ} (h : Trace Uh x y) :
    256 * y = 3 * (81 * x + 17) ∧ (3 ∣ x → x % 768 = 63) ∧ 3 ∣ y := by
  have h' : Trace [false, false, true] x y := h
  obtain ⟨a, ha, b, hb, c, hc, hcy⟩ := h'
  have ha' : 8 * (a + 1) = 9 * (x + 1) := ha
  have hb' : 8 * (b + 1) = 9 * (a + 1) := hb
  have hc' : 4 * c = 3 * b := hc
  have hcy' : c = y := hcy
  subst hcy'
  have e1 : 64 * (b + 1) = 81 * (x + 1) := by omega
  obtain ⟨u, hu⟩ : 64 ∣ x + 1 :=
    Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 64 81) ⟨b + 1, e1.symm⟩
  have hb2 : b + 1 = 81 * u := by clear ha' hb' hc'; omega
  clear ha' hb' e1
  exact ⟨by omega, fun h3 => resU hb2 hc' hu h3, by omega⟩

theorem trace_Vh {x y : ℕ} (h : Trace Vh x y) :
    2048 * y = 3 * (729 * x + 217) ∧ (3 ∣ x → x % 6144 = 2559) ∧ 3 ∣ y := by
  have h' : Trace [false, false, false, true] x y := h
  obtain ⟨a, ha, b, hb, d, hd, c, hc, hcy⟩ := h'
  have ha' : 8 * (a + 1) = 9 * (x + 1) := ha
  have hb' : 8 * (b + 1) = 9 * (a + 1) := hb
  have hd' : 8 * (d + 1) = 9 * (b + 1) := hd
  have hc' : 4 * c = 3 * d := hc
  have hcy' : c = y := hcy
  subst hcy'
  have e1 : 512 * (d + 1) = 729 * (x + 1) := by omega
  obtain ⟨u, hu⟩ : 512 ∣ x + 1 :=
    Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 512 729) ⟨d + 1, e1.symm⟩
  have hd2 : d + 1 = 729 * u := by clear ha' hb' hd' hc'; omega
  clear ha' hb' hd' e1
  exact ⟨by omega, fun h3 => resV hd2 hc' hu h3, by omega⟩

/-- Auch für Blöcke mit beliebigem Kontext: B^m ab x legal ⇒ 8^m ∣ x + 1 (allgemeines Lemma,
hier für U und V über `trace_Uh`, `trace_Vh` verwendet). -/
theorem trace_replicate_B {m : ℕ} : ∀ {x y : ℕ}, Trace (List.replicate m false) x y →
    8 ^ m ∣ x + 1 := by
  induction m with
  | zero => intro x y _; simp
  | succ m ih =>
    intro x y h
    obtain ⟨x1, h1, hw⟩ := h
    have h1' : 8 * (x1 + 1) = 9 * (x + 1) := h1
    obtain ⟨k, hk⟩ := ih hw
    -- 8 · 8^m · k = 9 (x+1), gcd(8^(m+1), 9) = 1
    have hcop : Nat.Coprime (8 ^ (m + 1)) 9 := by
      exact Nat.Coprime.pow_left _ (by norm_num)
    have hdvd : 8 ^ (m + 1) ∣ 9 * (x + 1) := ⟨k, by rw [← h1', hk]; ring⟩
    exact hcop.dvd_of_dvd_mul_left hdvd

theorem trace_ex_three_dvd : ∀ {l : List Bool} {x y : ℕ}, l ≠ [] → Trace (ex l) x y → 3 ∣ y
  | [], _, _, h, _ => absurd rfl h
  | c :: l, x, y, _, h => by
    rw [ex_cons] at h
    obtain ⟨m, hm, hl⟩ := trace_append.mp h
    rcases l with _ | ⟨d, l'⟩
    · have hmy : m = y := hl
      subst hmy
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm
        exact (trace_Uh hm).2.2
      · simp only [↓reduceIte] at hm
        exact (trace_Vh hm).2.2
    · exact trace_ex_three_dvd (List.cons_ne_nil d l') hl

/-- Kontextkonstante c: U ↦ 17/81, V ↦ 217/729. -/
noncomputable def cB (c : Bool) : ℝ := if c then 217 / 729 else 17 / 81

theorem cB_pos (c : Bool) : 0 < cB c := by
  cases c <;> norm_num [cB]

theorem block_real {c : Bool} {x m : ℕ} (hm : Trace (if c then Vh else Uh) x m) (hx : 0 < x) :
    (2 : ℝ) ^ pExp (if c then Vh else Uh) * m =
      3 ^ qExp (if c then Vh else Uh) * x * (1 + cB c / x) := by
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
    have e1 : (256 : ℝ) * m = 3 * (81 * x + 17) := by exact_mod_cast (trace_Uh hm).1
    rw [show pExp Uh = 8 from rfl, show qExp Uh = 5 from rfl]
    simp only [cB, Bool.false_eq_true, ↓reduceIte]
    field_simp
    linarith
  · simp only [↓reduceIte] at hm ⊢
    have e1 : (2048 : ℝ) * m = 3 * (729 * x + 217) := by exact_mod_cast (trace_Vh hm).1
    rw [show pExp Vh = 11 from rfl, show qExp Vh = 7 from rfl]
    simp only [cB, ↓reduceIte]
    field_simp
    linarith

/-- Blockstartzustände einer Spur über `ex l` mit Restklassen und Produktformel. -/
theorem blocks_of_trace : ∀ (l : List Bool) {x y : ℕ}, Trace (ex l) x y → 0 < x → 3 ∣ x →
    ∃ zs : List ℕ, zs.length = l.length ∧
      (∀ i < l.length, Trace (ex (l.take i)) x (zs.getD i 0) ∧ 0 < zs.getD i 0 ∧
        (l.getD i false = false → zs.getD i 0 % 768 = 63) ∧
        (l.getD i false = true → zs.getD i 0 % 6144 = 2559)) ∧
      (2 : ℝ) ^ pExp (ex l) * y =
        3 ^ qExp (ex l) * x * (List.zipWith (fun c (z : ℕ) => 1 + cB c / (z : ℝ)) l zs).prod
  | [], x, y, h, _, _ => by
    have hxy : x = y := h
    subst hxy
    refine ⟨[], rfl, fun i hi => absurd hi (by simp), ?_⟩
    simp [ex, pExp, qExp]
  | c :: l, x, y, h, hx, h3 => by
    have h' := h
    rw [ex_cons] at h'
    obtain ⟨m, hm, hl⟩ := trace_append.mp h'
    have hid := block_real hm hx
    have blk : 0 < m ∧ 3 ∣ m ∧ (c = false → x % 768 = 63) ∧ (c = true → x % 6144 = 2559) := by
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm
        obtain ⟨e1, e2, e3⟩ := trace_Uh hm
        exact ⟨by omega, e3, fun _ => e2 h3, fun h => absurd h (by simp)⟩
      · simp only [↓reduceIte] at hm
        obtain ⟨e1, e2, e3⟩ := trace_Vh hm
        exact ⟨by omega, e3, fun h => absurd h (by simp), fun _ => e2 h3⟩
    obtain ⟨hm0, hm3, hrU, hrV⟩ := blk
    obtain ⟨zs, hlen, hall, hprod⟩ := blocks_of_trace l hl hm0 hm3
    refine ⟨x :: zs, by simp [hlen], ?_, ?_⟩
    · intro i hi
      rcases i with _ | i
      · simp only [List.take_zero, List.getD_cons_zero]
        exact ⟨rfl, hx, hrU, hrV⟩
      · have hi' : i < l.length := by simpa using hi
        obtain ⟨t1, t2, t3, t4⟩ := hall i hi'
        simp only [List.take_succ_cons, List.getD_cons_succ]
        refine ⟨?_, t2, t3, t4⟩
        rw [ex_cons]
        exact trace_append.mpr ⟨m, hm, t1⟩
    · rw [ex_cons, pExp_append, qExp_append, pow_add, pow_add, List.zipWith_cons_cons,
        List.prod_cons]
      linear_combination (2 : ℝ) ^ pExp (if c then Vh else Uh) * hprod +
        ((3 : ℝ) ^ qExp (ex l) *
          (List.zipWith (fun c (z : ℕ) => 1 + cB c / (z : ℝ)) l zs).prod) * hid

/-! ### AP1: vom Produkt zur Masse -/

theorem prod_one_add_lt_exp : ∀ {ts : List ℝ}, (∀ t ∈ ts, 0 < t) → ts ≠ [] →
    (ts.map (fun t => 1 + t)).prod < Real.exp ts.sum
  | [], _, h => absurd rfl h
  | t :: ts, hp, _ => by
    have ht : 0 < t := hp t (by simp)
    have h1 : 1 + t < Real.exp t := by
      have := Real.add_one_lt_exp (ne_of_gt ht)
      linarith
    have hP : 0 < (ts.map (fun t => 1 + t)).prod := by
      apply List.prod_pos
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨u, hu, rfl⟩ := ha
      linarith [hp u (by simp [hu])]
    have hle : (ts.map (fun t => 1 + t)).prod ≤ Real.exp ts.sum := by
      rcases ts with _ | ⟨u, us⟩
      · simp
      · exact (prod_one_add_lt_exp (fun v hv => hp v (by simp [hv])) (List.cons_ne_nil _ _)).le
    rw [List.map_cons, List.prod_cons, List.sum_cons, Real.exp_add]
    calc (1 + t) * (ts.map (fun t => 1 + t)).prod < Real.exp t * (ts.map (fun t => 1 + t)).prod :=
          mul_lt_mul_of_pos_right h1 hP
      _ ≤ Real.exp t * Real.exp ts.sum := mul_le_mul_of_nonneg_left hle (Real.exp_pos t).le

theorem zip_sum_eq : ∀ (l : List Bool) (zs : List ℕ), zs.length = l.length →
    (List.zipWith (fun c (z : ℕ) => cB c / (z : ℝ)) l zs).sum =
      ∑ i ∈ Finset.range l.length, cB (l.getD i false) / ((zs.getD i 0 : ℕ) : ℝ)
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | c :: l, z :: zs, h => by
    rw [List.zipWith_cons_cons, List.sum_cons, zip_sum_eq l zs (by simpa using h),
      List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

/-- 9Λ < Σ 9 c_i / z_i für einen positiven Zyklus über `ex l` (l ≠ []). -/
theorem lam_lt_mass {l : List Bool} (hl : l ≠ []) {y : ℕ} (hy : 0 < y)
    (zs : List ℕ) (hlen : zs.length = l.length) (hpos : ∀ i < l.length, 0 < zs.getD i 0)
    (hprod : (2 : ℝ) ^ pExp (ex l) * y =
      3 ^ qExp (ex l) * y * (List.zipWith (fun c (z : ℕ) => 1 + cB c / (z : ℝ)) l zs).prod) :
    9 * ((pExp (ex l) : ℝ) * Real.log 2 - (qExp (ex l) : ℝ) * Real.log 3) <
      9 * ∑ i ∈ Finset.range l.length, cB (l.getD i false) / ((zs.getD i 0 : ℕ) : ℝ) := by
  set ts := List.zipWith (fun c (z : ℕ) => cB c / (z : ℝ)) l zs with hts
  have hmap : List.zipWith (fun c (z : ℕ) => 1 + cB c / (z : ℝ)) l zs =
      ts.map (fun t => 1 + t) := by
    rw [hts, List.map_zipWith]
  have htpos : ∀ t ∈ ts, 0 < t := by
    intro t ht
    rw [hts, List.mem_iff_getElem] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    simp only [List.length_zipWith] at hi
    rw [List.getElem_zipWith]
    have hil : i < l.length := by omega
    have hz := hpos i hil
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hz
    apply div_pos (cB_pos _)
    exact_mod_cast hz
  have hne : ts ≠ [] := by
    rw [hts]
    intro h
    have := congrArg List.length h
    simp only [List.length_zipWith, List.length_nil] at this
    have : 0 < l.length := List.length_pos_iff.mpr hl
    omega
  have hyr : (0 : ℝ) < y := by exact_mod_cast hy
  have h2 : (2 : ℝ) ^ pExp (ex l) = 3 ^ qExp (ex l) * (ts.map (fun t => 1 + t)).prod := by
    rw [← hmap]
    have := hprod
    field_simp at this ⊢
    nlinarith [this]
  have hPpos : 0 < (ts.map (fun t => 1 + t)).prod := by
    apply List.prod_pos
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨u, hu, rfl⟩ := ha
    linarith [htpos u hu]
  have hlog : (pExp (ex l) : ℝ) * Real.log 2 - (qExp (ex l) : ℝ) * Real.log 3 =
      Real.log (ts.map (fun t => 1 + t)).prod := by
    have := congrArg Real.log h2
    rw [Real.log_pow, Real.log_mul (by positivity) hPpos.ne', Real.log_pow] at this
    linarith
  have hlt : Real.log (ts.map (fun t => 1 + t)).prod < ts.sum := by
    rw [← Real.log_exp ts.sum]
    exact Real.log_lt_log hPpos (prod_one_add_lt_exp htpos hne)
  rw [hlog, ← zip_sum_eq l zs hlen]
  linarith

/-! ### AP1: paarweise verschiedene Blockstarts -/

theorem rot_cycle {l : List Bool} {y z i : ℕ} (hi : i ≤ l.length) (hcyc : Trace (ex l) y y)
    (hz : Trace (ex (l.take i)) y z) : Trace (ex (l.rotate i)) z z := by
  have hcyc' := hcyc
  rw [← List.take_append_drop i l, ex_append] at hcyc'
  obtain ⟨m, hm, hd⟩ := trace_append.mp hcyc'
  obtain ⟨-, hmz⟩ := cm_trace_det hm hz rfl
  subst hmz
  rw [List.rotate_eq_drop_append_take hi, ex_append]
  exact trace_append.mpr ⟨y, hd, hm⟩

theorem rotate_sub_of_eq {l : List Bool} {i j : ℕ} (hij : i < j) (hj : j < l.length)
    (h : l.rotate i = l.rotate j) : l.rotate (j - i) = l := by
  have h1 : (l.rotate i).rotate (l.length - i) = (l.rotate j).rotate (l.length - i) := by rw [h]
  rw [List.rotate_rotate, List.rotate_rotate, show i + (l.length - i) = l.length by omega,
    List.rotate_length, show j + (l.length - i) = (j - i) + l.length by omega,
    ← List.rotate_mod l ((j - i) + l.length), Nat.add_mod_right, List.rotate_mod] at h1
  exact h1.symm

theorem block_states_injective {l : List Bool}
    (hprim : ∀ k, 0 < k → k < l.length → l.rotate k ≠ l) {y : ℕ} (hcyc : Trace (ex l) y y)
    (zs : List ℕ) (hzs : ∀ i < l.length, Trace (ex (l.take i)) y (zs.getD i 0)) :
    ∀ i < l.length, ∀ j < l.length, zs.getD i 0 = zs.getD j 0 → i = j := by
  have key : ∀ i j, i < j → j < l.length → zs.getD i 0 = zs.getD j 0 → False := by
    intro i j hij hj heq
    have ci := rot_cycle (by omega) hcyc (hzs i (by omega))
    have cj := rot_cycle (by omega) hcyc (hzs j hj)
    rw [heq] at ci
    have hlen : (ex (l.rotate j)).length = (ex (l.rotate i)).length := by
      rw [ex_length, ex_length, List.length_rotate, List.length_rotate,
        (List.rotate_perm l j).count_eq, (List.rotate_perm l i).count_eq]
    obtain ⟨hw, -⟩ := cm_trace_det cj ci hlen
    have := ex_injective hw
    exact hprim (j - i) (by omega) (by omega) (rotate_sub_of_eq hij hj this.symm)
  intro i hi j hj heq
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h hj heq).elim
  · exact h
  · exact (key j i h hi heq.symm).elim

/-! ### AP2: Summen über arithmetische Progressionen -/

theorem sum_le_sum_range_card (f : ℕ → ℝ) (hf : Antitone f) (T : Finset ℕ) :
    ∑ t ∈ T, f t ≤ ∑ r ∈ Finset.range T.card, f r := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Finset.sum_range_succ]
    have hcard : s.card ≤ a := by
      calc s.card ≤ (Finset.range a).card :=
            Finset.card_le_card (fun x hx => Finset.mem_range.mpr (hlt x hx))
        _ = a := Finset.card_range a
    have := hf hcard
    linarith

theorem sum_inv_le_progression (S : Finset ℕ) {a M : ℕ} (hM : 0 < M) (ha : 0 < a)
    (hS : ∀ s ∈ S, s % M = a) :
    ∑ s ∈ S, (1 : ℝ) / s ≤ ∑ r ∈ Finset.range S.card, (1 : ℝ) / (a + M * r) := by
  have key : ∀ s ∈ S, s = a + M * (s / M) := by
    intro s hs
    have := Nat.mod_add_div s M
    rw [hS s hs] at this
    omega
  have hinj : Set.InjOn (fun s => s / M) S := by
    intro s hs t ht h
    simp only at h
    rw [key s hs, key t ht, h]
  have hanti : Antitone (fun r : ℕ => (1 : ℝ) / (a + M * r)) := by
    intro x y hxy
    have hx : (0 : ℝ) < a + M * x := by positivity
    apply one_div_le_one_div_of_le hx
    have : (x : ℝ) ≤ y := by exact_mod_cast hxy
    have hM' : (0 : ℝ) ≤ M := by positivity
    nlinarith
  calc ∑ s ∈ S, (1 : ℝ) / s = ∑ s ∈ S, (1 : ℝ) / ((a : ℝ) + M * ((s / M : ℕ) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro s hs
        conv_lhs => rw [key s hs]
        push_cast
        ring
    _ = ∑ t ∈ S.image (fun s => s / M), (1 : ℝ) / ((a : ℝ) + M * (t : ℝ)) :=
        (Finset.sum_image (f := fun t : ℕ => (1 : ℝ) / ((a : ℝ) + M * (t : ℝ))) hinj).symm
    _ ≤ ∑ r ∈ Finset.range (S.image (fun s => s / M)).card, (1 : ℝ) / ((a : ℝ) + M * (r : ℝ)) :=
        sum_le_sum_range_card _ hanti _
    _ = ∑ r ∈ Finset.range S.card, (1 : ℝ) / ((a : ℝ) + M * (r : ℝ)) := by
        rw [Finset.card_image_of_injOn hinj]

theorem log_succ_sub_le (k : ℕ) :
    1 / ((k : ℝ) + 2) ≤ Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) := by
  have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [← Real.log_div h2.ne' h1.ne']
  have := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
  rw [inv_div] at this
  have e : 1 - ((k : ℝ) + 1) / ((k : ℝ) + 2) = 1 / ((k : ℝ) + 2) := by field_simp; ring
  linarith

/-- Erster Summand und harmonischer Rest getrennt:
Σ_{r<N} 1/(a+Mr) ≤ 1/a + 1/(a+M) + log N / M. -/
theorem progression_bound (a M : ℝ) (ha : 0 < a) (hM : 0 < M) (N : ℕ) :
    ∑ r ∈ Finset.range N, 1 / (a + M * r) ≤ 1 / a + 1 / (a + M) + Real.log N / M := by
  have hb1 : 0 < 1 / (a + M) := by positivity
  have aux : ∀ k : ℕ, ∑ r ∈ Finset.range (k + 2), 1 / (a + M * r) ≤
      1 / a + 1 / (a + M) + Real.log ((k : ℝ) + 1) / M := by
    intro k
    induction k with
    | zero => simp [Finset.sum_range_succ]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hstep : 1 / (a + M * ((k + 2 : ℕ) : ℝ)) ≤
          (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) / M := by
        have hl := log_succ_sub_le k
        have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have h1 : 1 / (a + M * ((k + 2 : ℕ) : ℝ)) ≤ 1 / (M * ((k : ℝ) + 2)) := by
          apply one_div_le_one_div_of_le (by positivity)
          push_cast
          linarith
        have h2 : 1 / (M * ((k : ℝ) + 2)) = (1 / ((k : ℝ) + 2)) / M := by field_simp
        rw [h2] at h1
        calc _ ≤ (1 / ((k : ℝ) + 2)) / M := h1
          _ ≤ _ := by gcongr
      push_cast at ih hstep ⊢
      have e : ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 := by ring
      rw [e]
      have : Real.log ((k : ℝ) + 1) / M + (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) / M =
          Real.log ((k : ℝ) + 2) / M := by field_simp; ring
      linarith
  rcases N with _ | _ | k
  · simp only [Finset.range_zero, Finset.sum_empty, CharP.cast_eq_zero, Real.log_zero, zero_div,
      add_zero]
    positivity
  · rw [zero_add, Finset.sum_range_one, Nat.cast_zero, mul_zero, add_zero, Nat.cast_one,
      Real.log_one, zero_div, add_zero]
    linarith
  · have := aux k
    have hle : Real.log ((k : ℝ) + 1) ≤ Real.log (((k + 2 : ℕ) : ℝ)) := by
      apply Real.log_le_log (by positivity)
      push_cast
      linarith
    have : Real.log ((k : ℝ) + 1) / M ≤ Real.log (((k + 2 : ℕ) : ℝ)) / M := by gcongr
    linarith

theorem log_card_le {k n : ℕ} (hk : k ≤ n) (hn : 1 ≤ n) {B : ℝ} (hB : (n : ℝ) ≤ B) :
    Real.log k ≤ Real.log B := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [CharP.cast_eq_zero, Real.log_zero]
    exact Real.log_nonneg (le_trans hn' hB)
  · apply Real.log_le_log (by exact_mod_cast hk0)
    have : (k : ℝ) ≤ n := by exact_mod_cast hk
    linarith

/-! ### AP2: notwendige Zyklusungleichung -/

/-- Rotationen: aus einem positiven Umlauf einer Buchstabenrotation einen positiven Umlauf
über `ex l` selbst gewinnen. -/
theorem cycle_of_rotate {w : List Bool} {r s : ℕ} (hs : 0 < s) (h : Trace (w.rotate r) s s) :
    ∃ y, 0 < y ∧ Trace w y y := by
  rw [List.rotate_eq_drop_append_take_mod] at h
  obtain ⟨y, hd, ht⟩ := trace_append.mp h
  refine ⟨y, cm_trace_pos hd hs, ?_⟩
  rw [← List.take_append_drop (r % w.length) w]
  exact trace_append.mpr ⟨s, ht, hd⟩

/-- **AP2.** Für jede primitive Blockliste und jeden positiven Zyklus einer beliebigen
Buchstabenrotation: 9Λ < 339/10000 + 29/10000 · log(b/2), b = Zahl der B-Buchstaben. -/
theorem context_mass_bound {l : List Bool} (hprim : ∀ k, 0 < k → k < l.length → l.rotate k ≠ l)
    (hl : l ≠ []) {r s : ℕ} (hs : 0 < s) (htr : Trace ((ex l).rotate r) s s) :
    9 * ((pExp (ex l) : ℝ) * Real.log 2 - (qExp (ex l) : ℝ) * Real.log 3) <
      339 / 10000 + 29 / 10000 * Real.log (((ex l).count false : ℝ) / 2) := by
  obtain ⟨y, hy, hcyc⟩ := cycle_of_rotate hs htr
  have h3 := trace_ex_three_dvd hl hcyc
  obtain ⟨zs, hlen, hall, hprod⟩ := blocks_of_trace l hcyc hy h3
  have hmass := lam_lt_mass hl hy zs hlen (fun i hi => (hall i hi).2.1) hprod
  have hinj := block_states_injective hprim hcyc zs (fun i hi => (hall i hi).1)
  set n := l.length with hn
  have hn1 : 1 ≤ n := List.length_pos_iff.mpr hl
  -- Aufteilung nach Kontext
  have hVeq : ∑ i ∈ (Finset.range n).filter (fun i => l.getD i false = true),
      cB (l.getD i false) / ((zs.getD i 0 : ℕ) : ℝ) =
      217 / 729 * ∑ i ∈ (Finset.range n).filter (fun i => l.getD i false = true),
        (1 : ℝ) / (zs.getD i 0 : ℕ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
    simp only [cB, ↓reduceIte]
    ring
  have hUeq : ∑ i ∈ (Finset.range n).filter (fun i => ¬ l.getD i false = true),
      cB (l.getD i false) / ((zs.getD i 0 : ℕ) : ℝ) =
      17 / 81 * ∑ i ∈ (Finset.range n).filter (fun i => ¬ l.getD i false = true),
        (1 : ℝ) / (zs.getD i 0 : ℕ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    simp only [Bool.not_eq_true] at h
    rw [h]
    simp only [cB, Bool.false_eq_true, ↓reduceIte]
    ring
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n)
    (fun i => l.getD i false = true), hVeq, hUeq] at hmass
  set FU := (Finset.range n).filter (fun i => ¬ l.getD i false = true) with hFU
  set FV := (Finset.range n).filter (fun i => l.getD i false = true) with hFV
  have hinjU : Set.InjOn (fun i => zs.getD i 0) FU := by
    intro i hi j hj h
    rw [Finset.mem_coe, hFU, Finset.mem_filter, Finset.mem_range] at hi hj
    exact hinj i hi.1 j hj.1 h
  have hinjV : Set.InjOn (fun i => zs.getD i 0) FV := by
    intro i hi j hj h
    rw [Finset.mem_coe, hFV, Finset.mem_filter, Finset.mem_range] at hi hj
    exact hinj i hi.1 j hj.1 h
  have hU : ∑ i ∈ FU, (1 : ℝ) / (zs.getD i 0 : ℕ) ≤ 1 / 63 + 1 / 831 + Real.log FU.card / 768 := by
    have e := Finset.sum_image (f := fun s : ℕ => (1 : ℝ) / s) hinjU
    rw [← e]
    have hres : ∀ s ∈ FU.image (fun i => zs.getD i 0), s % 768 = 63 := by
      intro s hs
      rw [Finset.mem_image] at hs
      obtain ⟨i, hi, rfl⟩ := hs
      rw [hFU, Finset.mem_filter, Finset.mem_range] at hi
      exact (hall i hi.1).2.2.1 (by simpa using hi.2)
    have h1 := sum_inv_le_progression (FU.image (fun i => zs.getD i 0)) (a := 63) (M := 768)
      (by norm_num) (by norm_num) hres
    rw [Finset.card_image_of_injOn hinjU] at h1
    have h2 := progression_bound 63 768 (by norm_num) (by norm_num) FU.card
    have e3 : (1 : ℝ) / (63 + 768) = 1 / 831 := by norm_num
    push_cast at h1
    rw [e3] at h2
    linarith
  have hV : ∑ i ∈ FV, (1 : ℝ) / (zs.getD i 0 : ℕ) ≤
      1 / 2559 + 1 / 8703 + Real.log FV.card / 6144 := by
    have e := Finset.sum_image (f := fun s : ℕ => (1 : ℝ) / s) hinjV
    rw [← e]
    have hres : ∀ s ∈ FV.image (fun i => zs.getD i 0), s % 6144 = 2559 := by
      intro s hs
      rw [Finset.mem_image] at hs
      obtain ⟨i, hi, rfl⟩ := hs
      rw [hFV, Finset.mem_filter, Finset.mem_range] at hi
      exact (hall i hi.1).2.2.2 hi.2
    have h1 := sum_inv_le_progression (FV.image (fun i => zs.getD i 0)) (a := 2559) (M := 6144)
      (by norm_num) (by norm_num) hres
    rw [Finset.card_image_of_injOn hinjV] at h1
    have h2 := progression_bound 2559 6144 (by norm_num) (by norm_num) FV.card
    have e3 : (1 : ℝ) / (2559 + 6144) = 1 / 8703 := by norm_num
    push_cast at h1
    rw [e3] at h2
    linarith
  -- log der Klassengrößen ≤ log(b/2)
  have hb2 : (n : ℝ) ≤ ((ex l).count false : ℝ) / 2 := by
    rw [ex_count_false]
    push_cast
    have : (0 : ℝ) ≤ l.count true := by positivity
    linarith
  have hlogU : Real.log FU.card ≤ Real.log (((ex l).count false : ℝ) / 2) :=
    log_card_le (by simpa using Finset.card_filter_le (Finset.range n) _) hn1 hb2
  have hlogV : Real.log FV.card ≤ Real.log (((ex l).count false : ℝ) / 2) :=
    log_card_le (by simpa using Finset.card_filter_le (Finset.range n) _) hn1 hb2
  have hlogpos : 0 ≤ Real.log (((ex l).count false : ℝ) / 2) :=
    Real.log_nonneg (le_trans (by exact_mod_cast hn1) hb2)
  nlinarith [hU, hV, hlogU, hlogV, hlogpos]

/-! ### AP3: die Familie -/

/-- α = log(256/243). -/
noncomputable def famAlpha : ℝ := Real.log (256 / 243)
/-- β = log(9/8). -/
noncomputable def famBeta : ℝ := Real.log (9 / 8)
/-- j_n = ⌊(nα − log n / 900)/β⌋ (ganzzahliger Floor, dann natürliche Zahl). -/
noncomputable def famJ (n : ℕ) : ℕ :=
  (⌊((n : ℝ) * famAlpha - Real.log n / 900) / famBeta⌋).toNat

theorem famJ_eq (n : ℕ) :
    famJ n = ⌊((n : ℝ) * famAlpha - Real.log n / 900) / famBeta⌋₊ := Int.floor_toNat _

theorem famAlpha_eq : famAlpha = 8 * Real.log 2 - 5 * Real.log 3 := by
  rw [famAlpha, Real.log_div (by norm_num) (by norm_num),
    show (256 : ℝ) = 2 ^ 8 by norm_num, show (243 : ℝ) = 3 ^ 5 by norm_num,
    Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem famBeta_eq : famBeta = 2 * Real.log 3 - 3 * Real.log 2 := by
  rw [famBeta, Real.log_div (by norm_num) (by norm_num),
    show (9 : ℝ) = 3 ^ 2 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
    Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem famAlpha_ge : 13 / 256 ≤ famAlpha := by
  have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 256 / 243 by norm_num)
  rw [famAlpha]
  norm_num at this ⊢
  linarith

theorem famBeta_le : famBeta ≤ 1 / 8 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
  rw [famBeta]
  norm_num at this ⊢
  linarith

theorem famBeta_pos : 0 < famBeta := Real.log_pos (by norm_num)

theorem famAlpha_pos : 0 < famAlpha := by linarith [famAlpha_ge]

theorem two_famAlpha_le : 2 * famAlpha ≤ famBeta := by
  rw [famAlpha, famBeta, show (2 : ℝ) * Real.log (256 / 243) = Real.log ((256 / 243) ^ 2) by
    rw [Real.log_pow]; norm_num]
  apply Real.log_le_log (by norm_num)
  norm_num

/-- Λ der Expansion einer Blockliste mit n Blöcken, j V-Blöcken: Λ = nα − jβ. -/
theorem lam_ex_eq (l : List Bool) :
    (pExp (ex l) : ℝ) * Real.log 2 - (qExp (ex l) : ℝ) * Real.log 3 =
      (l.length : ℝ) * famAlpha - (l.count true : ℝ) * famBeta := by
  rw [pExp_ex, qExp_ex, famAlpha_eq, famBeta_eq]
  push_cast
  ring

/-- Grundabschätzungen für j = j_n bei n ≥ 3. -/
theorem famJ_facts {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ famJ n ∧ 2 * famJ n ≤ n ∧ famJ n < n ∧
      Real.log n / 900 ≤ (n : ℝ) * famAlpha - famJ n * famBeta ∧
      (n : ℝ) * famAlpha - famJ n * famBeta < Real.log n / 900 + famBeta := by
  set X := (n : ℝ) * famAlpha - Real.log n / 900 with hX
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hb := famBeta_pos
  have hlogn : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by linarith)
    linarith
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hXb : famBeta ≤ X := by
    have := famAlpha_ge
    have := famBeta_le
    rw [hX]
    nlinarith
  have hX0 : 0 ≤ X / famBeta := div_nonneg (by linarith) hb.le
  have hfl := Nat.floor_le hX0
  have hlt := Nat.lt_floor_add_one (X / famBeta)
  rw [famJ_eq, ← hX]
  set j := ⌊X / famBeta⌋₊ with hj
  have hjX : (j : ℝ) * famBeta ≤ X := by
    have := (le_div_iff₀ hb).mp hfl
    linarith
  have hXj : X < ((j : ℝ) + 1) * famBeta := by
    have := (div_lt_iff₀ hb).mp hlt
    linarith
  have hXa : X ≤ (n : ℝ) * famAlpha := by rw [hX]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hb]
    linarith
  · have h2 := two_famAlpha_le
    have : (2 * j : ℝ) * famBeta ≤ (n : ℝ) * famBeta := by nlinarith [famAlpha_pos]
    have : (2 * j : ℝ) ≤ n := le_of_mul_le_mul_right this hb
    exact_mod_cast this
  · have h2 := two_famAlpha_le
    have : (j : ℝ) * famBeta < (n : ℝ) * famBeta := by nlinarith [famAlpha_pos]
    have : (j : ℝ) < n := lt_of_mul_lt_mul_right this hb.le
    exact_mod_cast this
  · rw [hX] at hjX
    linarith
  · rw [hX] at hXj
    linarith

/-- **AP3.** log n/100 ≤ 9Λ < log n/100 + 9β für jede Blockliste der Familie (n ≥ 3). -/
theorem family_lambda_bounds {n : ℕ} (hn : 3 ≤ n) {l : List Bool} (hlen : l.length = n)
    (hcnt : l.count true = famJ n) :
    Real.log n / 100 ≤ 9 * ((pExp (ex l) : ℝ) * Real.log 2 - (qExp (ex l) : ℝ) * Real.log 3) ∧
      9 * ((pExp (ex l) : ℝ) * Real.log 2 - (qExp (ex l) : ℝ) * Real.log 3) <
        Real.log n / 100 + 9 * famBeta := by
  rw [lam_ex_eq, hlen, hcnt]
  obtain ⟨-, -, -, h1, h2⟩ := famJ_facts hn
  constructor <;> linarith

theorem rot_ne_of_prime {l : List Bool} (hp : l.length.Prime) (hc0 : 0 < l.count true)
    (hc1 : l.count true < l.length) : ∀ k, 0 < k → k < l.length → l.rotate k ≠ l := by
  intro k hk0 hkn hrot
  have hmul : ∀ m, l.rotate (k * m) = l := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, hrot]
  have hcop : Nat.Coprime l.length k := Nat.coprime_of_lt_prime (by omega) hkn hp
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop.symm hp.one_lt
  have h1 : l.rotate 1 = l := by rw [← hm, List.rotate_mod, hmul]
  obtain ⟨a, ha⟩ := List.rotate_one_eq_self_iff_eq_replicate.mp h1
  rw [ha] at hc0 hc1
  cases a <;> simp [List.count_replicate] at hc0 hc1

/-- R⁺ < 9Λ für große n der Familie (aus log n ≥ 5). -/
theorem family_rplus_lt {n : ℕ} (hn : 3 ≤ n) (h5 : 5 ≤ Real.log n) {l : List Bool}
    (hlen : l.length = n) (hcnt : l.count true = famJ n) :
    339 / 10000 + 29 / 10000 * Real.log (((ex l).count false : ℝ) / 2) <
      9 * ((pExp (ex l) : ℝ) * Real.log 2 - (qExp (ex l) : ℝ) * Real.log 3) := by
  obtain ⟨hlow, -⟩ := family_lambda_bounds hn hlen hcnt
  obtain ⟨-, -, hjn, -, -⟩ := famJ_facts hn
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : ((ex l).count false : ℝ) / 2 ≤ 3 / 2 * n := by
    rw [ex_count_false, hlen, hcnt]
    push_cast
    have : (famJ n : ℝ) ≤ n := by exact_mod_cast hjn.le
    linarith
  have hbpos : 0 < ((ex l).count false : ℝ) / 2 := by
    rw [ex_count_false, hlen]
    push_cast
    positivity
  have hlogb : Real.log (((ex l).count false : ℝ) / 2) ≤ Real.log n + 1 / 2 := by
    calc Real.log (((ex l).count false : ℝ) / 2) ≤ Real.log (3 / 2 * n) := Real.log_le_log hbpos hb
      _ = Real.log (3 / 2) + Real.log n := Real.log_mul (by norm_num) (by positivity)
      _ ≤ 1 / 2 + Real.log n := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
          linarith
      _ = Real.log n + 1 / 2 := by ring
  nlinarith

/-- **Hauptsatz (AP3).** Es gibt N, sodass für jede Primzahl n ≥ N, jede Blockliste l mit n
Blöcken und genau j_n V-Blöcken, jede Buchstabenrotation r und jeden Startwert s > 0 kein
geschlossener Umlauf existiert. Ohne externe Hypothese. -/
theorem family_no_cycle : ∃ N : ℕ, ∀ n, N ≤ n → n.Prime → ∀ l : List Bool, l.length = n →
    l.count true = famJ n → ∀ r s : ℕ, 0 < s → ¬ Trace ((ex l).rotate r) s s := by
  refine ⟨max 3 ⌈Real.exp 5⌉₊, ?_⟩
  intro n hN hp l hlen hcnt r s hs htr
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hN
  have h5 : 5 ≤ Real.log n := by
    have hc : (⌈Real.exp 5⌉₊ : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hN
    have := Nat.le_ceil (Real.exp 5)
    rw [← Real.log_exp 5]
    exact Real.log_le_log (Real.exp_pos 5) (by linarith)
  obtain ⟨hj1, -, hjn, -, -⟩ := famJ_facts hn3
  have hl : l ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  have hprim := rot_ne_of_prime (by rw [hlen]; exact hp) (by rw [hcnt]; omega)
    (by rw [hcnt, hlen]; exact hjn)
  have hup := context_mass_bound hprim hl hs htr
  have hlow := family_rplus_lt hn3 h5 hlen hcnt
  linarith

/-- Nichtvakuosität: für beliebig große Primzahlen n gibt es Listen der Familie; ihre
Expansion hat genau n A-Buchstaben, beginnt mit B, endet mit A, und auf jedes A folgt ein B
(also genau n zyklische Laufpaare). -/
theorem family_nonvacuous (N : ℕ) : ∃ n, N ≤ n ∧ n.Prime ∧ ∃ l : List Bool, l.length = n ∧
    l.count true = famJ n ∧ (ex l).count true = n ∧
    List.IsChain (fun a b => a = true → b = false) (ex l) ∧
    (ex l).head? = some false ∧ (ex l).getLast? = some true := by
  obtain ⟨n, hn, hp⟩ := Nat.exists_infinite_primes (max N 3)
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨-, -, hjn, -, -⟩ := famJ_facts hn3
  refine ⟨n, le_trans (le_max_left _ _) hn, hp,
    List.replicate (n - famJ n) false ++ List.replicate (famJ n) true, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp; omega
  · simp [List.count_replicate]
  · rw [ex_count_true]; simp; omega
  · exact ex_chain _
  · have : n - famJ n ≠ 0 := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero this
    rw [hk]
    simp [List.replicate_succ, ex_cons, Uh]
  · apply ex_getLast
    simp
    omega
where
  ex_chain : ∀ l : List Bool, List.IsChain (fun a b => a = true → b = false) (ex l)
    | [] => List.IsChain.nil
    | c :: l => by
      rw [ex_cons]
      apply List.IsChain.append
      · cases c <;> simp [Uh, Vh, List.isChain_cons]
      · exact ex_chain l
      · intro x hx y hy
        have hx' : x = true := by cases c <;> simp_all [Uh, Vh]
        rcases l with _ | ⟨d, l'⟩
        · simp [ex] at hy
        · cases d <;> simp_all [ex_cons, Uh, Vh]
  ex_getLast : ∀ l : List Bool, l ≠ [] → (ex l).getLast? = some true
    | [], h => absurd rfl h
    | c :: l, _ => by
      rw [ex_cons, List.getLast?_append]
      rcases l with _ | ⟨d, l'⟩
      · cases c <;> simp [ex, Uh, Vh]
      · rw [ex_getLast (d :: l') (List.cons_ne_nil _ _)]
        simp

/-! ### AP4: Trennung von den Vorfiltern -/

/-- Harmonischer Vorfilter H(b) = Σ_{r<b} 1/(7+8r). -/
noncomputable def harmonicH (b : ℕ) : ℝ := ∑ r ∈ Finset.range b, 1 / (7 + 8 * (r : ℝ))

/-- S(2) = 1/63 + 1/71. -/
noncomputable def S2 : ℝ := 1 / 63 + 1 / 71
/-- S(3) = 1/511 + 1/575 + 1/647. -/
noncomputable def S3 : ℝ := 1 / 511 + 1 / 575 + 1 / 647

theorem log_succ_le_sum (b : ℕ) :
    Real.log ((b : ℝ) + 1) ≤ ∑ r ∈ Finset.range b, 1 / ((r : ℝ) + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (b : ℝ) + 2 := by positivity
    have : Real.log ((b : ℝ) + 2) - Real.log ((b : ℝ) + 1) ≤ 1 / ((b : ℝ) + 1) := by
      rw [← Real.log_div h2.ne' h1.ne']
      have := Real.log_le_sub_one_of_pos (div_pos h2 h1)
      have e : ((b : ℝ) + 2) / ((b : ℝ) + 1) - 1 = 1 / ((b : ℝ) + 1) := by field_simp; ring
      linarith
    push_cast
    have e : (b : ℝ) + 1 + 1 = (b : ℝ) + 2 := by ring
    rw [e]
    linarith

theorem harmonicH_ge (b : ℕ) : Real.log ((b : ℝ) + 1) / 8 ≤ harmonicH b := by
  have h := log_succ_le_sum b
  have : ∑ r ∈ Finset.range b, 1 / ((r : ℝ) + 1) ≤ 8 * harmonicH b := by
    rw [harmonicH, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    have h1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < 7 + 8 * (r : ℝ) := by positivity
    rw [show 8 * (1 / (7 + 8 * (r : ℝ))) = 8 / (7 + 8 * (r : ℝ)) by ring, div_le_div_iff₀ h1 h2]
    linarith
  linarith

/-- **AP4.** Schließlich liegt 9Λ der Familie unter dem harmonischen Vorfilter H(b) und unter
der Laufmasse R = (n − j)S(2) + j S(3); zusammen mit `family_rplus_lt` trennt das R⁺ von
beiden Vorfiltern. -/
theorem family_beats_prefilters : ∃ N : ℕ, ∀ n, N ≤ n →
    9 * ((n : ℝ) * famAlpha - famJ n * famBeta) < harmonicH (2 * n + famJ n) ∧
      9 * ((n : ℝ) * famAlpha - famJ n * famBeta) < ((n : ℝ) - famJ n) * S2 + famJ n * S3 := by
  refine ⟨max 2000 ⌈Real.exp 10⌉₊, ?_⟩
  intro n hN
  have hn : 2000 ≤ n := le_trans (le_max_left _ _) hN
  have hnr : (2000 : ℝ) ≤ n := by exact_mod_cast hn
  have h10 : 10 ≤ Real.log n := by
    have hc : (⌈Real.exp 10⌉₊ : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hN
    have := Nat.le_ceil (Real.exp 10)
    rw [← Real.log_exp 10]
    exact Real.log_le_log (Real.exp_pos 10) (by linarith)
  obtain ⟨-, h2j, hjn, -, hup⟩ := famJ_facts (show 3 ≤ n by omega)
  have hbeta := famBeta_le
  have hlam : 9 * ((n : ℝ) * famAlpha - famJ n * famBeta) < Real.log n / 100 + 9 / 8 := by
    nlinarith
  constructor
  · have hH := harmonicH_ge (2 * n + famJ n)
    have hlog : Real.log n ≤ Real.log (((2 * n + famJ n : ℕ) : ℝ) + 1) := by
      apply Real.log_le_log (by linarith)
      push_cast
      have : (0 : ℝ) ≤ famJ n := by positivity
      linarith
    linarith
  · -- log n ≤ n/1000 + 998
    have hlogn : Real.log n ≤ n / 1000 + 998 := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 1000 by linarith)
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1000 by norm_num)
      rw [Real.log_div (by linarith) (by norm_num)] at h1
      linarith
    have hj2 : (2 * famJ n : ℝ) ≤ n := by exact_mod_cast h2j
    have hS2 : (1 : ℝ) / 63 ≤ S2 := by rw [S2]; norm_num
    have hS3 : (0 : ℝ) ≤ S3 := by rw [S3]; norm_num
    have hj0 : (0 : ℝ) ≤ famJ n := by positivity
    nlinarith

end Collatz414
