module

public import Collatz.OrbitMinima
public import Collatz.ShortCycle
public import Collatz.Termination

set_option linter.style.header false

/-!
# A1: Endliche Binomialschranke für Minimumspräfixe (Fahrplan 3.3)

Für K ≥ 0 sei S eine Menge von Startwerten s ∈ (2^K, 2^(K+1)], die je ein H-Wort v mit
K+1 ≤ p(v) ≤ K+3 besitzen, entlang dessen die Bahn nie unter s fällt.
Dann gilt (`shell_min_count`)

  |S| ≤ binomBound K = Σ_{p=K+1}^{K+3} Σ_{p ≤ 3h, 2h ≤ p, 2^p ≤ 2·3^(p−h)} binom(h, p−2h).

(Fahrplan-Notation: k = K+1, Schale (2^(k−1), 2^k], k ≤ p ≤ k+2.)
`forward_min_shell_count`: dasselbe für Vorwärtsminima unendlicher Bahnen, das Stoppwort
kommt aus `exists_stop`.

Beweis: Ein Wort mit h Schritten und b = p − 2h B-Schritten hat q = p − h.
Gleiches Wort ⇒ 2^p ∣ s − t (`trace_dvd`), in der Schale also s = t. Der Driftfilter
2^p ≤ 2·3^q ist `trace_drift`. Wörter fester Länge h mit b B-Schritten werden durch
`wordsLB h b` aufgezählt, |wordsLB h b| ≤ binom(h, b).
Stirling-Asymptotik und dyadische Summation sind hier nicht formalisiert.
-/

@[expose] public section

namespace Collatz414

/-! ### Wörter fester Länge und B-Zahl -/

/-- Alle Wörter der Länge h mit genau b B-Schritten (`false`). -/
def wordsLB : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | h + 1, 0 => (wordsLB h 0).image (List.cons true)
  | h + 1, b + 1 =>
      (wordsLB h (b + 1)).image (List.cons true) ∪ (wordsLB h b).image (List.cons false)

theorem card_wordsLB : ∀ h b, (wordsLB h b).card ≤ h.choose b
  | 0, 0 => by simp [wordsLB]
  | 0, b + 1 => by simp [wordsLB]
  | h + 1, 0 => by
    simp only [wordsLB]
    have h1 := card_wordsLB h 0
    have h2 : ((wordsLB h 0).image (List.cons true)).card ≤ (wordsLB h 0).card :=
      Finset.card_image_le
    have h3 : h.choose 0 = (h + 1).choose 0 := by simp
    omega
  | h + 1, b + 1 => by
    simp only [wordsLB]
    have h6 : (h + 1).choose (b + 1) = h.choose b + h.choose (b + 1) := Nat.choose_succ_succ h b
    have h1 := card_wordsLB h b
    have h2 := card_wordsLB h (b + 1)
    have h3 := Finset.card_union_le ((wordsLB h (b + 1)).image (List.cons true))
      ((wordsLB h b).image (List.cons false))
    have h4 : ((wordsLB h (b + 1)).image (List.cons true)).card ≤ (wordsLB h (b + 1)).card :=
      Finset.card_image_le
    have h5 : ((wordsLB h b).image (List.cons false)).card ≤ (wordsLB h b).card :=
      Finset.card_image_le
    omega

theorem mem_wordsLB : ∀ (v : List Bool), v ∈ wordsLB v.length (v.count false)
  | [] => by simp [wordsLB]
  | true :: v => by
    have ih := mem_wordsLB v
    have hc : (true :: v).count false = v.count false := by simp
    rw [List.length_cons, hc]
    cases hb : v.count false with
    | zero =>
      rw [hb] at ih
      simp only [wordsLB]
      exact Finset.mem_image_of_mem _ ih
    | succ b =>
      rw [hb] at ih
      simp only [wordsLB]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ih)
  | false :: v => by
    have ih := mem_wordsLB v
    have hc : (false :: v).count false = v.count false + 1 := by simp
    rw [List.length_cons, hc]
    simp only [wordsLB]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ih)

/-! ### Exponenten über Länge und B-Zahl -/

theorem pExp_eq (v : List Bool) : pExp v = 2 * v.length + v.count false := by
  induction v with
  | nil => simp [pExp]
  | cons c v ih => cases c <;> simp [pExp, ih] <;> omega

theorem qExp_eq (v : List Bool) : qExp v = v.length + v.count false := by
  induction v with
  | nil => simp [qExp]
  | cons c v ih => cases c <;> simp [qExp, ih] <;> omega

/-! ### Zielmenge der Stoppwörter und Binomialschranke -/

/-- Wörter mit K+1 ≤ p ≤ K+3 und Driftfilter 2^p ≤ 2·3^q, nach (p, h) aufgeschlüsselt. -/
def stopWords (K : ℕ) : Finset (List Bool) :=
  (Finset.Icc (K + 1) (K + 3)).biUnion fun p =>
    ((Finset.range (p + 1)).filter
        fun h => p ≤ 3 * h ∧ 2 * h ≤ p ∧ 2 ^ p ≤ 2 * 3 ^ (p - h)).biUnion
      fun h => wordsLB h (p - 2 * h)

/-- Σ_{p=K+1}^{K+3} Σ_h binom(h, p−2h) über die zulässigen h. -/
def binomBound (K : ℕ) : ℕ :=
  ∑ p ∈ Finset.Icc (K + 1) (K + 3),
    ∑ h ∈ (Finset.range (p + 1)).filter
        (fun h => p ≤ 3 * h ∧ 2 * h ≤ p ∧ 2 ^ p ≤ 2 * 3 ^ (p - h)),
      h.choose (p - 2 * h)

theorem card_stopWords (K : ℕ) : (stopWords K).card ≤ binomBound K := by
  unfold stopWords binomBound
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => ?_)
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun h _ => ?_)
  exact card_wordsLB h (p - 2 * h)

theorem mem_stopWords {K : ℕ} {v : List Bool} (h1 : K + 1 ≤ pExp v) (h2 : pExp v ≤ K + 3)
    (hd : 2 ^ pExp v ≤ 2 * 3 ^ qExp v) : v ∈ stopWords K := by
  have hp := pExp_eq v
  have hq := qExp_eq v
  have hcl := count_true_add_false v
  unfold stopWords
  rw [Finset.mem_biUnion]
  refine ⟨pExp v, Finset.mem_Icc.mpr ⟨h1, h2⟩, ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨v.length, ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_range]
    have hqe : qExp v = pExp v - v.length := by omega
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [← hqe]
    exact hd
  · have hb : pExp v - 2 * v.length = v.count false := by omega
    rw [hb]
    exact mem_wordsLB v

/-! ### Hauptsatz -/

theorem shell_min_count (K : ℕ) (S : Finset ℕ)
    (hS : ∀ s ∈ S, 2 ^ K < s ∧ s ≤ 2 ^ (K + 1) ∧ ∃ (v : List Bool) (y : ℕ), Trace v s y ∧
      K + 1 ≤ pExp v ∧ pExp v ≤ K + 3 ∧
      ∀ (w₁ w₂ : List Bool) (z : ℕ), w₁ ++ w₂ = v → Trace w₁ s z → s ≤ z) :
    S.card ≤ binomBound K := by
  classical
  have hex : ∀ s ∈ S, ∃ (v : List Bool) (y : ℕ), Trace v s y ∧
      K + 1 ≤ pExp v ∧ pExp v ≤ K + 3 ∧
      ∀ (w₁ w₂ : List Bool) (z : ℕ), w₁ ++ w₂ = v → Trace w₁ s z → s ≤ z :=
    fun s hs => (hS s hs).2.2
  choose! f y hf using hex
  have hK := lt_two_pow' K
  refine le_trans (Finset.card_le_card_of_injOn f ?_ ?_) (card_stopWords K)
  · intro s hs
    obtain ⟨t, p1, p2, hm⟩ := hf s hs
    obtain ⟨s1, -, -⟩ := hS s hs
    apply mem_stopWords p1 p2
    apply trace_drift (f s) (by omega) t hm
    have h3 := pExp_eq (f s)
    have h4 := count_true_add_false (f s)
    omega
  · intro a ha b hb hab
    obtain ⟨ta, pa, -, -⟩ := hf a ha
    obtain ⟨tb, -, -, -⟩ := hf b hb
    obtain ⟨a1, a2, -⟩ := hS a ha
    obtain ⟨b1, b2, -⟩ := hS b hb
    rw [hab] at ta pa
    have hd := trace_dvd ta tb
    have hpow : 2 ^ (K + 1) ≤ 2 ^ pExp (f b) := Nat.pow_le_pow_right (by norm_num) pa
    have e : (2:ℕ) ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
    have l1 : a < b + 2 ^ pExp (f b) := by omega
    have l2 : b < a + 2 ^ pExp (f b) := by omega
    have l1z : (a:ℤ) < b + 2 ^ pExp (f b) := by exact_mod_cast l1
    have l2z : (b:ℤ) < a + 2 ^ pExp (f b) := by exact_mod_cast l2
    have habs : |(a:ℤ) - b| < 2 ^ pExp (f b) := by
      rw [abs_lt]
      constructor <;> linarith
    have h0 := Int.eq_zero_of_abs_lt_dvd hd habs
    omega

/-- Korollar: Vorwärtsminima unendlicher H-Bahnen in der Schale (2^K, 2^(K+1)]. -/
theorem forward_min_shell_count (K : ℕ) (S : Finset ℕ)
    (hS : ∀ s ∈ S, 2 ^ K < s ∧ s ≤ 2 ^ (K + 1) ∧ ForwardMin s) :
    S.card ≤ binomBound K := by
  apply shell_min_count K S
  intro s hs
  obtain ⟨h1, h2, x, hx0, hx, hmin⟩ := hS s hs
  refine ⟨h1, h2, ?_⟩
  have hP : 0 < 2 ^ K := by positivity
  obtain ⟨L, hL1, hL2⟩ := exists_stop x (2 ^ K) (Nat.succ_le_of_lt hP)
  refine ⟨fwdWord x 0 L, x (0 + L), ?_, ?_, ?_, ?_⟩
  · rw [← hx0]
    exact fwd_trace x hx L 0
  · by_contra hc
    have h3 : 2 ^ pExp (fwdWord x 0 L) ≤ 2 ^ K :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · by_contra hc
    have h3 : 2 ^ (K + 4) ≤ 2 ^ pExp (fwdWord x 0 L) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : (2:ℕ) ^ (K + 4) = 16 * 2 ^ K := by rw [pow_add]; ring
    omega
  · intro w₁ w₂ z heq ht
    rw [← hx0] at ht
    rw [fwd_prefix_state x hx w₁ w₂ 0 L z heq ht]
    exact hmin _

end Collatz414
