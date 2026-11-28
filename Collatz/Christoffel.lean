module

public import Collatz.NeighborSwap

set_option linter.style.header false

/-!
# Keine balancierten H-Zyklen (A3, Tausch-Paket Teil 2)

Für a, b ≥ 1 und n = a + b sei `gw a b s m` das Wort der Länge m, dessen k-ter Buchstabe
A (`true`) ist genau dann, wenn (s + k·b) mod n < a. Dann gilt:

* `gw a b 0 n` ist das untere Christoffel-(mechanische) Wort mit a A- und b B-Schritten, und
  `gw a b (s + t·b) n` ist eine Rotation von `gw a b s n` (`gw_rotation`). Für teilerfremde
  a, b sind die Wörter `gw a b s n` (s beliebig) also genau die Konjugierten des
  Christoffel-Worts (`exists_shift`).
* `christoffel_pair`: `gw a b (a−1) n = A B R` und `gw a b a n = B A R` mit demselben R.
* `no_christoffel_cycle`: Kein Wort `gw a b s n` (a, b teilerfremd) ist geschlossen,
  über `no_closed_traces_ABR_BAR`.
* `pow_root`: Ist u^(k+1) geschlossen bei x, dann schon u (affine Monotonie).
* `no_balanced_cycle`: Kein geschlossenes Wort (gw a b s n)^(k+1), a, b ≥ 1 teilerfremd.

Zyklisch balancierte Wörter mit beiden Buchstaben sind genau die Konjugierten von Potenzen
von Christoffel-Wörtern (Lothaire, Algebraic Combinatorics on Words, Kap. 2); die Fälle
Aⁿ, Bⁿ erledigen `noPureACycle` und `noPureBCycle`.
Ohne Rhin, ohne `native_decide`, für jeden Startwert.
-/

@[expose] public section

namespace Collatz414

/-! ### Residuenwörter -/

/-- k-ter Buchstabe A genau dann, wenn (s + k·b) mod (a+b) < a. -/
def gw (a b : ℕ) : ℕ → ℕ → List Bool
  | _, 0 => []
  | s, m + 1 => decide (s % (a + b) < a) :: gw a b (s + b) m

theorem gw_congr (a b m : ℕ) : ∀ {s s' : ℕ}, s % (a + b) = s' % (a + b) →
    gw a b s m = gw a b s' m := by
  induction m with
  | zero => intro s s' _; rfl
  | succ m ih =>
    intro s s' h
    have h' : (s + b) % (a + b) = (s' + b) % (a + b) := by
      rw [Nat.add_mod, h, ← Nat.add_mod]
    simp only [gw, h, ih h']

theorem gw_append (a b : ℕ) : ∀ (m₁ m₂ s : ℕ),
    gw a b s (m₁ + m₂) = gw a b s m₁ ++ gw a b (s + m₁ * b) m₂ := by
  intro m₁
  induction m₁ with
  | zero => intro m₂ s; simp [gw]
  | succ m ih =>
    intro m₂ s
    rw [show m + 1 + m₂ = (m + m₂) + 1 by omega]
    simp only [gw, ih m₂ (s + b), List.cons_append]
    rw [show s + b + m * b = s + (m + 1) * b by ring]

theorem gw_head2 (a b c m : ℕ) : gw a b c (m + 2)
    = decide (c % (a + b) < a) :: decide ((c + b) % (a + b) < a) :: gw a b (c + b + b) m :=
  rfl

/-- Verschiebung des Residuums um t·b ist eine Rotation. -/
theorem gw_rotation (a b s t : ℕ) (ht : t ≤ a + b) :
    ∃ u v, gw a b s (a + b) = u ++ v ∧ gw a b (s + t * b) (a + b) = v ++ u := by
  refine ⟨gw a b s t, gw a b (s + t * b) (a + b - t), ?_, ?_⟩
  · have e := gw_append a b t (a + b - t) s
    rw [Nat.add_sub_cancel' ht] at e
    exact e
  · have hm : (s + t * b + (a + b - t) * b) % (a + b) = s % (a + b) := by
      have e : t * b + (a + b - t) * b = (a + b) * b := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' ht]
      rw [show s + t * b + (a + b - t) * b = s + (a + b) * b by omega]
      exact Nat.add_mul_mod_self_left s (a + b) b
    have e2 := gw_append a b (a + b - t) t (s + t * b)
    rw [Nat.sub_add_cancel ht, gw_congr a b t hm] at e2
    exact e2

theorem gw_rotate {a b s x : ℕ} (t : ℕ) (ht : t ≤ a + b)
    (h : Trace (gw a b s (a + b)) x x) : ∃ y, Trace (gw a b (s + t * b) (a + b)) y y := by
  obtain ⟨u, v, e1, e2⟩ := gw_rotation a b s t ht
  rw [e1] at h
  rw [e2]
  exact trace_rotate h

/-- Jedes Residuum ist durch eine Rotation erreichbar (b invertierbar modulo a+b). -/
theorem exists_shift {b n : ℕ} (hcop : Nat.Coprime b n) (hn : 1 < n) (s c : ℕ) :
    ∃ t, t < n ∧ (s + t * b) % n = c % n := by
  obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hn
  refine ⟨(c + (n - 1) * s) * m % n, Nat.mod_lt _ (by omega), ?_⟩
  have h1 : (c + (n - 1) * s) * m % n * b ≡ (c + (n - 1) * s) * m * b [MOD n] :=
    (Nat.mod_modEq _ _).mul_right _
  have hbm : b * m ≡ 1 [MOD n] := by
    change b * m % n = 1 % n
    rw [hm.2, Nat.mod_eq_of_lt hn]
  have h2 : (c + (n - 1) * s) * m * b ≡ (c + (n - 1) * s) * 1 [MOD n] := by
    rw [show (c + (n - 1) * s) * m * b = (c + (n - 1) * s) * (b * m) by ring]
    exact hbm.mul_left _
  have hns : (n - 1) * s + s = n * s := by
    have e : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    calc (n - 1) * s + s = (n - 1 + 1) * s := by ring
      _ = n * s := by rw [e]
  have h3 : s + (c + (n - 1) * s) * 1 = c + n * s := by omega
  have h4 : s + (c + (n - 1) * s) * m % n * b ≡ s + (c + (n - 1) * s) * 1 [MOD n] :=
    (h1.trans h2).add_left s
  rw [h3] at h4
  have h5 : c + n * s ≡ c [MOD n] := Nat.add_mul_mod_self_left c n s
  exact h4.trans h5

theorem gw_reach {a b s c x : ℕ} (hcop : Nat.Coprime b (a + b)) (hn : 1 < a + b)
    (h : Trace (gw a b s (a + b)) x x) : ∃ y, Trace (gw a b c (a + b)) y y := by
  obtain ⟨t, ht, hst⟩ := exists_shift hcop hn s c
  obtain ⟨y, hy⟩ := gw_rotate t ht.le h
  exact ⟨y, by rwa [gw_congr a b (a + b) hst] at hy⟩

/-! ### Das Paar ABR / BAR -/

theorem not_mod_shift {b n : ℕ} (hcop : Nat.Coprime b n) {j : ℕ} (hj0 : 0 < j) (hjn : j < n)
    (r : ℕ) : (r + j * b) % n ≠ r % n := by
  intro h
  have h0 := Nat.sub_mod_eq_zero_of_mod_eq h
  rw [Nat.add_sub_cancel_left] at h0
  have hd : n ∣ j * b := Nat.dvd_of_mod_eq_zero h0
  have := Nat.le_of_dvd hj0 (hcop.symm.dvd_of_dvd_mul_right hd)
  omega

/-- Außerhalb der Schwellen a−1 und n−1 ändert eine Verschiebung um 1 keinen Buchstaben. -/
theorem gw_shift_eq (a b : ℕ) (ha : 0 < a) (hn : 1 < a + b) : ∀ (m c : ℕ),
    (∀ k < m, (c + k * b) % (a + b) ≠ a - 1 ∧ (c + k * b) % (a + b) ≠ a + b - 1) →
    gw a b c m = gw a b (c + 1) m := by
  intro m
  induction m with
  | zero => intro c _; rfl
  | succ m ih =>
    intro c hk
    have h0 := hk 0 (by omega)
    simp only [zero_mul, add_zero] at h0
    have hr : c % (a + b) < a + b := Nat.mod_lt _ (by omega)
    have h1 : (c + 1) % (a + b) = c % (a + b) + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hn]
      exact Nat.mod_eq_of_lt (by omega)
    have ih' := ih (c + b) (fun k hkm => by
      have := hk (k + 1) (by omega)
      rwa [show c + (k + 1) * b = c + b + k * b by ring] at this)
    simp only [gw]
    rw [h1, show c + 1 + b = c + b + 1 by ring, ← ih']
    congr 1
    exact decide_eq_decide.mpr (by omega)

theorem christoffel_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime b (a + b)) :
    gw a b (a - 1) (a + b) = true :: false :: gw a b (a + b + b) (a + b - 2) ∧
    gw a b a (a + b) = false :: true :: gw a b (a + b + b) (a + b - 2) := by
  have hn2 : 2 ≤ a + b := by omega
  -- Schwanz von gw (a−1) stimmt mit dem von gw a überein
  have htail : gw a b (a - 1 + b + b) (a + b - 2) = gw a b (a + b + b) (a + b - 2) := by
    rw [gw_shift_eq a b ha (by omega) (a + b - 2) (a - 1 + b + b) ?_]
    · rw [show a - 1 + b + b + 1 = a + b + b by omega]
    · intro k hk
      have e1 : (a - 1) % (a + b) = a - 1 := Nat.mod_eq_of_lt (by omega)
      have e2 : (a - 1 + b) % (a + b) = a + b - 1 := by
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      constructor
      · intro h
        apply not_mod_shift hcop (j := k + 2) (by omega) (by omega) (a - 1)
        rw [e1, show a - 1 + (k + 2) * b = a - 1 + b + b + k * b by ring]
        exact h
      · intro h
        apply not_mod_shift hcop (j := k + 1) (by omega) (by omega) (a - 1 + b)
        rw [e2, show a - 1 + b + (k + 1) * b = a - 1 + b + b + k * b by ring]
        exact h
  constructor
  · have e := gw_head2 a b (a - 1) (a + b - 2)
    rw [Nat.sub_add_cancel hn2] at e
    have e1 : (a - 1) % (a + b) = a - 1 := Nat.mod_eq_of_lt (by omega)
    have e2 : (a - 1 + b) % (a + b) = a + b - 1 := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have d1 : decide (a - 1 < a) = true := decide_eq_true (by omega)
    have d2 : decide (a + b - 1 < a) = false := decide_eq_false (by omega)
    rw [e1, e2, d1, d2, htail] at e
    exact e
  · have e := gw_head2 a b a (a + b - 2)
    rw [Nat.sub_add_cancel hn2] at e
    have e1 : a % (a + b) = a := Nat.mod_eq_of_lt (by omega)
    have e2 : (a + b) % (a + b) = 0 := Nat.mod_self _
    have d1 : decide (a < a) = false := decide_eq_false (by omega)
    have d2 : decide (0 < a) = true := decide_eq_true ha
    rw [e1, e2, d1, d2] at e
    exact e

/-- Kein Konjugiertes eines primitiven Christoffel-Worts ist geschlossen. -/
theorem no_christoffel_cycle {a b s x : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime b (a + b)) (h : Trace (gw a b s (a + b)) x x) : False := by
  obtain ⟨y, hy⟩ := gw_reach (c := a - 1) hcop (by omega) h
  obtain ⟨z, hz⟩ := gw_reach (c := a) hcop (by omega) h
  obtain ⟨e1, e2⟩ := christoffel_pair ha hb hcop
  rw [e1] at hy
  rw [e2] at hz
  exact no_closed_traces_ABR_BAR _ hy hz

/-! ### Potenzen: Wurzelreduktion -/

/-- u^k. -/
def powW (u : List Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => u ++ powW u k

theorem pow_mono (u : List Bool) (k : ℕ) : ∀ {x y z : ℕ}, Trace u x y →
    Trace (powW u k) y z → (x < y → x < z) ∧ (y < x → z < x) := by
  induction k with
  | zero =>
    intro x y z _ h2
    simp only [powW, Trace] at h2
    subst h2
    omega
  | succ k ih =>
    intro x y z h1 h2
    simp only [powW] at h2
    obtain ⟨y₁, hy, hrest⟩ := trace_append.mp h2
    have hd := trace_diff u hy h1
    obtain ⟨i1, i2⟩ := ih hy hrest
    have hP : (0:ℤ) < 2 ^ pExp u := by positivity
    have hQ : (0:ℤ) < 3 ^ qExp u := by positivity
    constructor
    · intro hxy
      have hxyz : (0:ℤ) < (y:ℤ) - x := by omega
      have hy1 : (0:ℤ) < (y₁:ℤ) - y := by
        by_contra hc
        have hc' := not_lt.mp hc
        nlinarith [mul_pos hQ hxyz]
      have := i1 (by omega)
      omega
    · intro hyx
      have hxyz : (0:ℤ) < (x:ℤ) - y := by omega
      have hy1 : (0:ℤ) < (y:ℤ) - y₁ := by
        by_contra hc
        have hc' := not_lt.mp hc
        nlinarith [mul_pos hQ hxyz]
      have := i2 (by omega)
      omega

/-- Ist u^(k+1) geschlossen bei x, dann schon u. -/
theorem pow_root {u : List Bool} {k x : ℕ} (h : Trace (powW u (k + 1)) x x) : Trace u x x := by
  simp only [powW] at h
  obtain ⟨y, hy, hrest⟩ := trace_append.mp h
  obtain ⟨i1, i2⟩ := pow_mono u k hy hrest
  have hxy : y = x := by
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact absurd (i1 hlt) (lt_irrefl x)
    · exact heq.symm
    · exact absurd (i2 hgt) (lt_irrefl x)
  rw [hxy] at hy
  exact hy

/-! ### Hauptsatz -/

/-- Kein H-Zyklus hat ein zyklisch balanciertes Wort mit beiden Buchstaben:
kein geschlossenes (gw a b s (a+b))^(k+1) mit a, b ≥ 1 teilerfremd. -/
theorem no_balanced_cycle {a b s k x : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (h : Trace (powW (gw a b s (a + b)) (k + 1)) x x) : False := by
  have hc : Nat.Coprime b (a + b) := Nat.coprime_add_self_right.mpr hcop.symm
  exact no_christoffel_cycle ha hb hc (pow_root h)

end Collatz414
