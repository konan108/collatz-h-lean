module

public import Collatz.NormalForm

set_option linter.style.header false

/-!
# ZR-1/ZR-2: Klassifikation zweier gleichgerichteter Rotations-Tausche

Wörter als Bitlisten (false = U = B²A, true = V = B³A), zyklisch, Länge n ungerade.
`TwoSwapRot l t a e`: die Rotation von l um t (Lean-Konvention
`(l.rotate t)[i] = l[(i + t) % n]`, `List.getElem_rotate`) unterscheidet sich von l genau
durch zwei disjunkte Tausche UV → VU an den Stellen a und e.

* `SwapData.exists_inv`: t ist modulo n invertierbar (Bahnargument, n ungerade).
* `SwapData.classify_cases`: in der Koordinate k = b·i mod n (b = t⁻¹) liegen die V-Blöcke
  entweder in (0, b] ∪ (m, m + b] (Normalform) oder in (0, m + b − n] ∪ (m, b]
  (ungerade V-Anzahl 2b − n).
* `TwoSwapRot.classify`: bei gerader V-Anzahl ist l eine Rotation von `nfBits n b m` mit
  b = t⁻¹, b + 1 ≤ m, 2m < n; V-Anzahl 2b.
* `TwoSwapRot.unique`: die Tauschstellen sind eindeutig; `TwoSwapRot.rotate`: Verschiebung.
* `NFParams.twoSwap`: jedes Normalformwort hat genau diese zwei Tausche (an 0 und L).
* `NFParams.noRun3_iff`: kein UUU/VVV ⇔ n ≤ m + 3b (Randfall n − m = 3b zulässig).
* `NFParams.m_unique` (ZR-2): m ist durch das zyklische Wort eindeutig bestimmt.
* `NFParams.offset_unique` (ZR-1): der Rotationsversatz ist eindeutig (t = b⁻¹ mod n).
* `zr2_forward`, `zr2_backward`: Klassifikation in beide Richtungen.

Ohne EllisonBound und RhinBound. Lokal vorab gegen dieselbe Lean- und Mathlib-Version gebaut.
-/

@[expose] public section

namespace Collatz414

/-! ### Abstrakte Klassifikation (Schwerpunkt bei Position 0) -/

/-- Rotation um t unterscheidet sich von c genau durch zwei disjunkte Tausche UV → VU
an den Stellen 0 und e (Indizes modulo n). -/
structure SwapData (n t e : ℕ) (c : ℕ → Bool) : Prop where
  hodd : n % 2 = 1
  ht : t < n
  he : e < n
  e0 : e ≠ 0
  e1 : e ≠ 1
  e2 : e + 1 ≠ n
  v0 : c 0 = false
  v1 : c 1 = true
  ve : c e = false
  ve1 : c ((e + 1) % n) = true
  w0 : c (t % n) = true
  w1 : c ((1 + t) % n) = false
  we : c ((e + t) % n) = true
  we1 : c (((e + 1) % n + t) % n) = false
  rest : ∀ i < n, i ≠ 0 → i ≠ 1 → i ≠ e → i ≠ (e + 1) % n → c ((i + t) % n) = c i

theorem bool_drop (p : ℕ → Bool) {N : ℕ} (h1 : p 1 = true) (hN : p N = false) (hN1 : 1 ≤ N) :
    ∃ j, 1 ≤ j ∧ j < N ∧ p j = true ∧ p (j + 1) = false := by
  by_contra hcon
  have key : ∀ j, 1 ≤ j → j ≤ N → p j = true := by
    intro j hj1 hjN
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact h1
      · have hpj := ih (by omega) (by omega)
        cases hq : p (j + 1)
        · exact absurd ⟨j, hj, by omega, hpj, hq⟩ hcon
        · rfl
  have := key N hN1 le_rfl
  rw [hN] at this
  exact absurd this (by decide)

theorem bool_rise (p : ℕ → Bool) {N : ℕ} (h1 : p 1 = false) (hN : p N = true) (hN1 : 1 ≤ N) :
    ∃ j, 1 ≤ j ∧ j < N ∧ p j = false ∧ p (j + 1) = true := by
  obtain ⟨j, h1j, hjN, ha, hb⟩ := bool_drop (fun j => !p j) (by simp [h1]) (by simp [hN]) hN1
  exact ⟨j, h1j, hjN, by simpa using ha, by simpa using hb⟩

theorem orbit_succ (n t s j : ℕ) : ((s + j * t) % n + t) % n = (s + (j + 1) * t) % n := by
  rw [Nat.mod_add_mod, Nat.add_mul, Nat.one_mul, Nat.add_assoc]

theorem orbit_full {n t s : ℕ} (hs : s < n) : (s + n * t) % n = s := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

theorem natmod_of_zmod {n x y : ℕ} (hy : y < n) (h : (x : ZMod n) = y) : x % n = y := by
  have := (ZMod.natCast_eq_natCast_iff' x y n).mp h
  rwa [Nat.mod_eq_of_lt hy] at this

theorem zmod_of_natmod {n x y : ℕ} (h : x % n = y) : (x : ZMod n) = y := by
  rw [← h, ZMod.natCast_mod]

theorem inv_of_zmod {n t B : ℕ} (hn : 1 < n) (h : (B : ZMod n) * t = 1) :
    ∃ b, b < n ∧ b * t % n = 1 := by
  refine ⟨B % n, Nat.mod_lt _ (by omega), natmod_of_zmod hn ?_⟩
  push_cast
  rw [ZMod.natCast_mod, h]

namespace SwapData

variable {n t e : ℕ} {c : ℕ → Bool} (S : SwapData n t e c)
include S

theorem n_ge : 5 ≤ n := by
  have := S.hodd; have := S.he; have := S.e0; have := S.e1; have := S.e2; omega

/-- Abfall entlang der t-Bahn von 0 trifft 1 oder e + 1. -/
theorem drop0 : ∃ j, (j * t) % n = 1 ∨ (j * t) % n = (e + 1) % n := by
  have hn := S.n_ge
  obtain ⟨j, -, -, hj, hj'⟩ := bool_drop (fun j => c ((0 + j * t) % n)) (N := n)
    (by simpa using S.w0) (by simp [S.v0]) (by omega)
  refine ⟨j, ?_⟩
  simp only [Nat.zero_add] at hj hj'
  have hy : j * t % n < n := Nat.mod_lt _ (by omega)
  by_contra hcon
  rw [not_or] at hcon
  have h0 : j * t % n ≠ 0 := fun h => by rw [h, S.v0] at hj; exact absurd hj (by decide)
  have he : j * t % n ≠ e := fun h => by rw [h, S.ve] at hj; exact absurd hj (by decide)
  have := S.rest _ hy h0 hcon.1 he hcon.2
  have e1 := orbit_succ n t 0 j
  simp only [Nat.zero_add] at e1
  rw [e1, hj, hj'] at this
  exact absurd this (by decide)

/-- Anstieg entlang der t-Bahn von 1 trifft 0 oder e. -/
theorem rise1 : ∃ j, (1 + j * t) % n = 0 ∨ (1 + j * t) % n = e := by
  have hn := S.n_ge
  obtain ⟨j, -, -, hj, hj'⟩ := bool_rise (fun j => c ((1 + j * t) % n)) (N := n)
    (by simpa using S.w1) (by simp [orbit_full (show 1 < n by omega), S.v1]) (by omega)
  refine ⟨j, ?_⟩
  have hy : (1 + j * t) % n < n := Nat.mod_lt _ (by omega)
  by_contra hcon
  rw [not_or] at hcon
  have h1 : (1 + j * t) % n ≠ 1 := fun h => by rw [h, S.v1] at hj; exact absurd hj (by decide)
  have he1 : (1 + j * t) % n ≠ (e + 1) % n := fun h => by
    rw [h, S.ve1] at hj; exact absurd hj (by decide)
  have := S.rest _ hy hcon.1 h1 hcon.2 he1
  rw [orbit_succ, hj, hj'] at this
  exact absurd this (by decide)

/-- Schritt A: t ist modulo n invertierbar. -/
theorem exists_inv : ∃ b, b < n ∧ b * t % n = 1 := by
  have hn := S.n_ge
  obtain ⟨j1, hj1⟩ := S.drop0
  obtain ⟨j2, hj2⟩ := S.rise1
  have hN : ((n - 1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  rcases hj1 with h1 | h1
  · apply inv_of_zmod (B := j1) (by omega)
    have := zmod_of_natmod h1
    push_cast at this
    exact this
  rcases hj2 with h2 | h2
  · apply inv_of_zmod (B := (n - 1) * j2) (by omega)
    have := zmod_of_natmod h2
    push_cast at this ⊢
    linear_combination (↑j2 * ↑t) * hN - this
  · have hh : 2 * (((n + 1) / 2 : ℕ) : ZMod n) = 1 := by
      have e : 2 * ((n + 1) / 2) = n + 1 := by have := S.hodd; omega
      have := congrArg (fun z : ℕ => (z : ZMod n)) e
      push_cast at this
      rw [this, ZMod.natCast_self, zero_add]
    apply inv_of_zmod (B := (j1 + (n - 1) * j2) * ((n + 1) / 2)) (by omega)
    have h1' := zmod_of_natmod h1
    have h2' := zmod_of_natmod h2
    rw [ZMod.natCast_mod] at h1'
    push_cast at h1' h2' ⊢
    set h := (((n + 1) / 2 : ℕ) : ZMod n)
    linear_combination (↑j2 * h * ↑t) * hN + h * h1' - h * h2' + hh

end SwapData

/-! ### Schritt B: Koordinate k = b·i mod n -/

/-- Zählformel entlang der t-Bahn: Anstiege bei 0 und m, Abstiege bei b und M₂. -/
def Fv (b m M2 k : ℕ) : ℤ :=
  (if 0 < k then 1 else 0) + (if m < k then 1 else 0) - (if b < k then 1 else 0) -
    (if M2 < k then 1 else 0)

theorem ite_lt_succ (p k : ℕ) :
    (if p < k + 1 then (1 : ℤ) else 0) = (if p < k then 1 else 0) + (if k = p then 1 else 0) := by
  split_ifs <;> omega

theorem Fv_succ (b m M2 k : ℕ) :
    Fv b m M2 (k + 1) = Fv b m M2 k + (if k = 0 then 1 else 0) + (if k = m then 1 else 0) -
      (if k = b then 1 else 0) - (if k = M2 then 1 else 0) := by
  unfold Fv
  rw [ite_lt_succ 0, ite_lt_succ m, ite_lt_succ b, ite_lt_succ M2]
  linear_combination

theorem bval (x : Bool) : (if x = true then (1 : ℤ) else 0) = 0 ↔ x = false := by
  cases x <;> simp

theorem bval1 (x : Bool) : (if x = true then (1 : ℤ) else 0) = 1 ↔ x = true := by
  cases x <;> simp

namespace SwapData

variable {n t e : ℕ} {c : ℕ → Bool} (S : SwapData n t e c) {b : ℕ} (hb : b < n)
  (hbt : b * t % n = 1)
include S hb hbt

omit S hb in
theorem hbtz : (b : ZMod n) * t = 1 := by
  have := zmod_of_natmod hbt
  push_cast at this
  exact this

omit S hb in
theorem pos_inv {k : ℕ} (hk : k < n) : b * (k * t % n) % n = k := by
  apply natmod_of_zmod hk
  rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul]
  linear_combination (k : ZMod n) * hbtz hbt

omit S hb in
theorem pos_rec {i : ℕ} (hi : i < n) : b * i % n * t % n = i := by
  apply natmod_of_zmod hi
  rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul]
  linear_combination (i : ZMod n) * hbtz hbt

omit S hb in
theorem pos_inj {k k' : ℕ} (hk : k < n) (hk' : k' < n) (h : k * t % n = k' * t % n) : k = k' := by
  rw [← pos_inv hbt hk, ← pos_inv hbt hk', h]

omit hb in
theorem pos_M2 : (b * e % n + b) % n * t % n = (e + 1) % n := by
  apply natmod_of_zmod (Nat.mod_lt _ (by have := S.n_ge; omega))
  simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_mod, Nat.cast_one]
  linear_combination ((e : ZMod n) + 1) * hbtz hbt

/-- Werteformel entlang der Bahn: c(k·t mod n) = F(k) für k ≤ n. -/
theorem formula {k : ℕ} (hk : k ≤ n) :
    (if c (k * t % n) = true then (1 : ℤ) else 0) =
      Fv b (b * e % n) ((b * e % n + b) % n) k := by
  have hn := S.n_ge
  set m := b * e % n with hm
  set M2 := (m + b) % n with hM2
  have hmn : m < n := Nat.mod_lt _ (by omega)
  have hM2n : M2 < n := Nat.mod_lt _ (by omega)
  have pb : b * t % n = 1 := hbt
  have pm : m * t % n = e := pos_rec hbt S.he
  have pM : M2 * t % n = (e + 1) % n := S.pos_M2 hbt
  have he1 : (e + 1) % n = e + 1 := Nat.mod_eq_of_lt (by have := S.e2; have := S.he; omega)
  have he0 := S.e0
  rw [he1] at pM
  induction k with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_mod, S.v0]
    unfold Fv
    simp
  | succ k ih =>
    have ih := ih (by omega)
    have hkn : k < n := by omega
    have hsucc : (k * t % n + t) % n = (k + 1) * t % n := by
      have := orbit_succ n t 0 k
      simpa using this
    rw [Fv_succ, ← ih]
    have hy : k * t % n < n := Nat.mod_lt _ (by omega)
    by_cases h0 : k * t % n = 0
    · have hk0 : k = 0 := pos_inj hbt hkn (by omega) (by rw [h0]; simp)
      subst hk0
      have : (0 + 1) * t % n = t % n := by simp
      rw [this, S.w0]
      have hm0 : 0 ≠ m := fun h => S.e0 (by rw [← pm, ← h]; simp)
      have hb0 : 0 ≠ b := fun h => by rw [← h] at pb; simp at pb
      have hM0 : 0 ≠ M2 := fun h => by
        have z : 0 * t % n = 0 := by simp
        rw [h] at z; omega
      simp [S.v0, hm0, hb0, hM0]
    by_cases h1 : k * t % n = 1
    · have hkb : k = b := pos_inj hbt hkn hb (by rw [h1, pb])
      rw [← hsucc, h1, S.w1, S.v1]
      have hbm : b ≠ m := fun h => S.e1 (by rw [← pm, ← h, pb])
      have hbM : b ≠ M2 := fun h => by rw [← h, pb] at pM; omega
      have hb0 : b ≠ 0 := fun h => by rw [h] at pb; simp at pb
      simp [hkb, hbm, hbM, hb0]
    by_cases h2 : k * t % n = e
    · have hkm : k = m := pos_inj hbt hkn hmn (by rw [h2, pm])
      rw [← hsucc, h2, S.we, S.ve]
      have hm0 : m ≠ 0 := fun h => S.e0 (by rw [← pm, h]; simp)
      have hmb : m ≠ b := fun h => S.e1 (by rw [← pm, h, pb])
      have hmM : m ≠ M2 := fun h => by rw [h, pM] at pm; omega
      simp [hkm, hm0, hmb, hmM]
    by_cases h3 : k * t % n = (e + 1) % n
    · have h3' : k * t % n = e + 1 := by rw [h3, he1]
      have hkM : k = M2 := pos_inj hbt hkn hM2n (by rw [h3', pM])
      rw [← hsucc, h3, S.we1, S.ve1]
      have hM0 : M2 ≠ 0 := fun h => by
        have z : 0 * t % n = 0 := by simp
        rw [← h] at z; omega
      have hMb : M2 ≠ b := fun h => by rw [h, pb] at pM; omega
      have hMm : M2 ≠ m := fun h => by rw [h, pm] at pM; omega
      simp [hkM, hM0, hMb, hMm]
    · rw [← hsucc, S.rest _ hy h0 h1 h2 h3]
      have hk0 : k ≠ 0 := fun h => h0 (by rw [h]; simp)
      have hkb : k ≠ b := fun h => h1 (by rw [h, pb])
      have hkm : k ≠ m := fun h => h2 (by rw [h, pm])
      have hkM : k ≠ M2 := fun h => h3 (by rw [h, pM, he1])
      simp [hk0, hkb, hkm, hkM]

end SwapData

namespace SwapData

variable {n t e : ℕ} {c : ℕ → Bool} (S : SwapData n t e c) {b : ℕ} (hb : b < n)
  (hbt : b * t % n = 1)
include S hb hbt

omit hbt in
theorem M2_val : (b * e % n + b < n ∧ (b * e % n + b) % n = b * e % n + b) ∨
    (n ≤ b * e % n + b ∧ (b * e % n + b) % n = b * e % n + b - n) := by
  have hn := S.n_ge
  have hm : b * e % n < n := Nat.mod_lt _ (by omega)
  rcases Nat.lt_or_ge (b * e % n + b) n with h | h
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · refine Or.inr ⟨h, ?_⟩
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

/-- Die beiden möglichen Lagen der vier Wechselstellen. -/
theorem order : (b < b * e % n ∧ b * e % n + b < n) ∨ (b * e % n < b ∧ n ≤ b * e % n + b) := by
  have hn := S.n_ge
  have hmn : b * e % n < n := Nat.mod_lt _ (by omega)
  have pm : b * e % n * t % n = e := pos_rec hbt S.he
  have hF := S.formula hb hbt (k := b * e % n) hmn.le
  rw [pm, S.ve] at hF
  have hm0 : b * e % n ≠ 0 := fun h => S.e0 (by rw [← pm, h]; simp)
  have hbm : b ≠ b * e % n := fun h => S.e1 (by rw [← pm, ← h, hbt])
  have hb0 : b ≠ 0 := fun h => by rw [h] at hbt; simp at hbt
  have hMv := S.M2_val hb
  unfold Fv at hF
  simp only [Bool.false_eq_true, ite_false] at hF
  split_ifs at hF <;> omega

theorem val_eq {k : ℕ} (hk : k < n) :
    c (k * t % n) = decide (Fv b (b * e % n) ((b * e % n + b) % n) k = 1) := by
  have hF := S.formula hb hbt hk.le
  cases hc : c (k * t % n)
  · rw [hc] at hF
    simp only [Bool.false_eq_true, ite_false] at hF
    rw [← hF]
    decide
  · rw [hc] at hF
    simp only [ite_true] at hF
    rw [← hF]
    decide

/-- Hauptsatz der abstrakten Klassifikation. -/
theorem classify_cases :
    (b < b * e % n ∧ b * e % n + b < n ∧
        ∀ i < n, c i = nfInd b (b * e % n) (b * i % n)) ∨
      (b * e % n < b ∧ n ≤ b * e % n + b ∧
        ∀ i < n, c i = decide ((0 < b * i % n ∧ b * i % n ≤ b * e % n + b - n) ∨
          (b * e % n < b * i % n ∧ b * i % n ≤ b))) := by
  have hn := S.n_ge
  have hMv := S.M2_val hb
  rcases S.order hb hbt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨h1, h2, fun i hi => ?_⟩
    have hk : b * i % n < n := Nat.mod_lt _ (by omega)
    rw [← pos_rec hbt hi, S.val_eq hb hbt hk, pos_rec hbt hi]
    unfold nfInd Fv
    apply decide_eq_decide.mpr
    split_ifs <;> omega
  · refine Or.inr ⟨h1, h2, fun i hi => ?_⟩
    have hk : b * i % n < n := Nat.mod_lt _ (by omega)
    rw [← pos_rec hbt hi, S.val_eq hb hbt hk, pos_rec hbt hi]
    unfold Fv
    apply decide_eq_decide.mpr
    split_ifs <;> omega

end SwapData

/-! ### Zählen und Umordnen -/

theorem count_two_ioc (α1 β1 α2 β2 : ℕ) (h1 : α1 ≤ β1) (h2 : β1 ≤ α2) (h3 : α2 ≤ β2) (L : ℕ) :
    ((List.range L).map (fun k => decide ((α1 < k ∧ k ≤ β1) ∨ (α2 < k ∧ k ≤ β2)))).count true =
      (min L (β1 + 1) - min L (α1 + 1)) + (min L (β2 + 1) - min L (α2 + 1)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih]
    by_cases h : (α1 < L ∧ L ≤ β1) ∨ (α2 < L ∧ L ≤ β2) <;> simp [h] <;> omega

theorem eq_of_zmod {n x y : ℕ} (hx : x < n) (hy : y < n) (h : (x : ZMod n) = y) : x = y := by
  have := natmod_of_zmod hy h
  rwa [Nat.mod_eq_of_lt hx] at this

theorem perm_mul_mod {n b t : ℕ} (hn : 0 < n) (hbt : b * t % n = 1) :
    ((List.range n).map (fun i => b * i % n)).Perm (List.range n) := by
  have hinj : ∀ i < n, ∀ j < n, b * i % n = b * j % n → i = j := by
    intro i hi j hj h
    rw [← SwapData.pos_rec hbt hi, ← SwapData.pos_rec hbt hj, h]
  refine (List.Nodup.subperm (List.Nodup.map_on ?_ List.nodup_range) ?_).perm_of_length_le
    (by simp)
  · intro x hx y hy hxy
    simp only [List.mem_range] at hx hy
    exact hinj x hx y hy hxy
  · intro x hx
    simp only [List.mem_map, List.mem_range] at hx ⊢
    obtain ⟨a, -, rfl⟩ := hx
    exact Nat.mod_lt _ hn

theorem getD_lt {l : List Bool} {i : ℕ} (hi : i < l.length) : l.getD i false = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem getD_rot (l : List Bool) (t : ℕ) {i : ℕ} (hi : i < l.length) :
    (l.rotate t).getD i false = l.getD ((i + t) % l.length) false := by
  have h1 : i < (l.rotate t).length := by simpa using hi
  have h2 : (i + t) % l.length < l.length := Nat.mod_lt _ (by omega)
  rw [getD_lt h1, getD_lt h2, List.getElem_rotate]

theorem list_ext_getD {l l' : List Bool} (h : l.length = l'.length)
    (h' : ∀ i < l.length, l.getD i false = l'.getD i false) : l = l' := by
  apply List.ext_getElem h
  intro i h1 h2
  rw [← getD_lt h1, ← getD_lt h2]
  exact h' i h1

theorem nfBits_getD {n b m i : ℕ} (hi : i < n) :
    (nfBits n b m).getD i false = nfInd b m (b * i % n) := by
  rw [getD_lt (by rw [nfBits_length]; exact hi), nfBits_get]

/-! ### Zwei disjunkte Tausche UV → VU unter einer Rotation -/

/-- Die Rotation von l um t unterscheidet sich von l genau durch zwei disjunkte Tausche
UV → VU an den Stellen a und e (false = U, true = V; Indizes modulo n = |l|). -/
structure TwoSwapRot (l : List Bool) (t a e : ℕ) : Prop where
  ht : t < l.length
  ha : a < l.length
  he : e < l.length
  d1 : a ≠ e
  d2 : (a + 1) % l.length ≠ e
  d3 : (e + 1) % l.length ≠ a
  la : l.getD a false = false
  la1 : l.getD ((a + 1) % l.length) false = true
  le : l.getD e false = false
  le1 : l.getD ((e + 1) % l.length) false = true
  rot : ∀ i < l.length, (l.rotate t).getD i false =
    if i = a ∨ i = e then true
    else if i = (a + 1) % l.length ∨ i = (e + 1) % l.length then false
    else l.getD i false

namespace TwoSwapRot

variable {l : List Bool} {t a e : ℕ} (T : TwoSwapRot l t a e)
include T

theorem symm : TwoSwapRot l t e a := by
  refine ⟨T.ht, T.he, T.ha, T.d1.symm, T.d3, T.d2, T.le, T.le1, T.la, T.la1, fun i hi => ?_⟩
  rw [T.rot i hi]
  by_cases h : i = a ∨ i = e
  · have h' : i = e ∨ i = a := h.symm
    simp [h, h']
  · have h' : ¬ (i = e ∨ i = a) := fun h'' => h h''.symm
    by_cases g : i = (a + 1) % l.length ∨ i = (e + 1) % l.length
    · have g' : i = (e + 1) % l.length ∨ i = (a + 1) % l.length := g.symm
      simp [h, h', g, g']
    · have g' : ¬ (i = (e + 1) % l.length ∨ i = (a + 1) % l.length) := fun g'' => g g''.symm
      simp [h, h', g, g']

/-- Basisfall a = 0: die Bedingungen des abstrakten Satzes. -/
theorem toSwapData (hodd : l.length % 2 = 1) (ha0 : a = 0) :
    SwapData l.length t e (fun i => l.getD i false) := by
  subst ha0
  have hn : 1 < l.length := by have := T.he; have := T.d1; omega
  have hn0 : 0 < l.length := by omega
  have h1 : (0 + 1) % l.length = 1 := Nat.mod_eq_of_lt hn
  have hla1 := T.la1
  rw [h1] at hla1
  have d2 := T.d2
  rw [h1] at d2
  have e2 : e + 1 ≠ l.length := fun h => T.d3 (by rw [h, Nat.mod_self])
  have hrot := T.rot
  refine ⟨hodd, T.ht, T.he, T.d1.symm, d2.symm, e2, T.la, hla1, T.le, T.le1, ?_, ?_, ?_, ?_, ?_⟩
  · have := hrot 0 hn0
    rw [getD_rot l t hn0] at this
    simpa using this
  · have := hrot 1 hn
    rw [getD_rot l t hn] at this
    simpa [h1, T.d1.symm, d2] using this
  · have := hrot e T.he
    rw [getD_rot l t T.he] at this
    simpa using this
  · have hlt : (e + 1) % l.length < l.length := Nat.mod_lt _ hn0
    have := hrot _ hlt
    rw [getD_rot l t hlt] at this
    have n1 : (e + 1) % l.length ≠ 0 := T.d3
    have n2 : (e + 1) % l.length ≠ e := by
      rw [Nat.mod_eq_of_lt (by have := T.he; omega)]; omega
    simpa [n1, n2, h1] using this
  · intro i hi i0 i1 ie ie1
    have := hrot i hi
    rw [getD_rot l t hi] at this
    rw [this]
    have g1 : ¬ (i = 0 ∨ i = e) := by omega
    have g2 : ¬ (i = (0 + 1) % l.length ∨ i = (e + 1) % l.length) := by rw [h1]; omega
    simp only [g1, g2, ite_false]

end TwoSwapRot

/-! ### Verschiebung der Tauschstellen unter Rotation -/

/-- Index x nach Rotation um r: (x − r) mod n. -/
def sh (n r x : ℕ) : ℕ := (x + (n - r % n)) % n

theorem sh_lt {n r x : ℕ} (hn : 0 < n) : sh n r x < n := Nat.mod_lt _ hn

theorem sh_zmod {n r x : ℕ} (hn : 0 < n) : (sh n r x : ZMod n) = x - r := by
  unfold sh
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (Nat.mod_lt _ hn).le, ZMod.natCast_self,
    ZMod.natCast_mod]
  linear_combination

theorem sh_iff {n r x i : ℕ} (hn : 0 < n) (hi : i < n) (hx : x < n) :
    i = sh n r x ↔ (i + r) % n = x := by
  constructor
  · intro h
    apply natmod_of_zmod hx
    rw [h, Nat.cast_add, sh_zmod hn]
    linear_combination
  · intro h
    apply eq_of_zmod hi (sh_lt hn)
    rw [sh_zmod hn, ← zmod_of_natmod h, Nat.cast_add]
    linear_combination

theorem sh_succ {n r x : ℕ} (hn : 0 < n) : (sh n r x + 1) % n = sh n r ((x + 1) % n) := by
  apply eq_of_zmod (Nat.mod_lt _ hn) (sh_lt hn)
  rw [ZMod.natCast_mod, Nat.cast_add, sh_zmod hn, sh_zmod hn, ZMod.natCast_mod, Nat.cast_add]
  linear_combination

theorem sh_add {n r x : ℕ} (hn : 0 < n) (hx : x < n) : (sh n r x + r) % n = x :=
  (sh_iff hn (sh_lt hn) hx).mp rfl

theorem sh_inj {n r x y : ℕ} (hn : 0 < n) (hx : x < n) (hy : y < n) (h : sh n r x = sh n r y) :
    x = y := by
  rw [← sh_add (r := r) hn hx, ← sh_add (r := r) hn hy, h]

namespace TwoSwapRot

variable {l : List Bool} {t a e : ℕ} (T : TwoSwapRot l t a e)
include T

/-- Rotiert man l um r, so wandern die Tauschstellen nach a − r und e − r. -/
theorem rotate (r : ℕ) : TwoSwapRot (l.rotate r) t (sh l.length r a) (sh l.length r e) := by
  have hn : 0 < l.length := by have := T.ha; omega
  have hlen : (l.rotate r).length = l.length := List.length_rotate l r
  have ha1 : (a + 1) % l.length < l.length := Nat.mod_lt _ hn
  have he1 : (e + 1) % l.length < l.length := Nat.mod_lt _ hn
  refine ⟨by rw [hlen]; exact T.ht, by rw [hlen]; exact sh_lt hn, by rw [hlen]; exact sh_lt hn,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => T.d1 (sh_inj hn T.ha T.he h)
  · rw [hlen, sh_succ hn]
    exact fun h => T.d2 (sh_inj hn ha1 T.he h)
  · rw [hlen, sh_succ hn]
    exact fun h => T.d3 (sh_inj hn he1 T.ha h)
  · rw [getD_rot _ _ (sh_lt hn), sh_add hn T.ha]
    exact T.la
  · rw [hlen, sh_succ hn, getD_rot _ _ (sh_lt hn), sh_add hn ha1]
    exact T.la1
  · rw [getD_rot _ _ (sh_lt hn), sh_add hn T.he]
    exact T.le
  · rw [hlen, sh_succ hn, getD_rot _ _ (sh_lt hn), sh_add hn he1]
    exact T.le1
  · intro i hi
    rw [hlen] at hi
    rw [hlen]
    have hj : (i + r) % l.length < l.length := Nat.mod_lt _ hn
    rw [List.rotate_rotate, Nat.add_comm r t, ← List.rotate_rotate,
      getD_rot _ _ (by rw [List.length_rotate]; exact hi), List.length_rotate, T.rot _ hj,
      getD_rot _ _ hi, sh_succ hn, sh_succ hn]
    simp only [sh_iff hn hi T.ha, sh_iff hn hi T.he, sh_iff hn hi ha1, sh_iff hn hi he1]

/-- Die Tauschstellen sind eindeutig (bis auf Reihenfolge). -/
theorem unique {a' e' : ℕ} (T' : TwoSwapRot l t a' e') :
    (a' = a ∧ e' = e) ∨ (a' = e ∧ e' = a) := by
  have pos : ∀ x, x < l.length → l.getD x false = false → (l.rotate t).getD x false = true →
      x = a ∨ x = e := by
    intro x hx h1 h2
    rw [T.rot x hx] at h2
    by_cases hc : x = a ∨ x = e
    · exact hc
    · exfalso
      simp only [hc, ite_false] at h2
      split_ifs at h2
      rw [h1] at h2
      exact absurd h2 (by decide)
  have h1 := pos a' T'.ha T'.la (by rw [T'.rot a' T'.ha]; simp)
  have h2 := pos e' T'.he T'.le (by rw [T'.rot e' T'.he]; simp)
  have := T'.d1
  omega

end TwoSwapRot

/-! ### Klassifikation auf Listenebene -/

theorem getD_map_range (f : ℕ → Bool) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i false = f i := by
  rw [getD_lt (by simpa using hi)]
  simp

theorem count_nf {n b m : ℕ} (hb : b < n) (hmb : m + b + 1 ≤ n) (hbm : b < m) :
    (nfBits n b m).count true = 2 * b := by
  have hn : 0 < n := by omega
  unfold nfBits
  rw [nf_count_range hb (by omega) hbm,
    hA_eval hn (show b * n = n * b + 0 by rw [Nat.mul_comm, Nat.add_zero]),
    hA_eval hn (show b * n = n * b + 0 by rw [Nat.mul_comm, Nat.add_zero]),
    Nat.div_eq_of_lt (show 0 + (n - b - 0 - 1) < n by omega),
    Nat.div_eq_of_lt (show 0 + (n - b - m - 1) < n by omega)]
  omega

theorem inv_unique {n t b b' : ℕ} (hb : b < n) (hb' : b' < n) (h : b * t % n = 1)
    (h' : b' * t % n = 1) : b = b' := by
  apply eq_of_zmod hb hb'
  have z := zmod_of_natmod h
  have z' := zmod_of_natmod h'
  push_cast at z z'
  linear_combination (b' : ZMod n) * z - (b : ZMod n) * z'

theorem sh_self {n a : ℕ} (hn : 0 < n) : sh n a a = 0 := by
  apply eq_of_zmod (sh_lt hn) hn
  rw [sh_zmod hn]
  simp

namespace TwoSwapRot

variable {l : List Bool} {t a e : ℕ} (T : TwoSwapRot l t a e)
include T

/-- ZR-2 (⇒), Basisfall a = 0: mit b = t⁻¹ und m = b·e mod n ist l das Normalformwort. -/
theorem classify_base (hodd : l.length % 2 = 1) (heven : l.count true % 2 = 0) (ha0 : a = 0) :
    ∃ b, b < l.length ∧ b * t % l.length = 1 ∧ b < b * e % l.length ∧
      b * e % l.length + b < l.length ∧ l = nfBits l.length b (b * e % l.length) := by
  have S := T.toSwapData hodd ha0
  have hn := S.n_ge
  obtain ⟨b, hb, hbt⟩ := S.exists_inv
  refine ⟨b, hb, hbt, ?_⟩
  have hl : l = (List.range l.length).map (fun i => l.getD i false) :=
    list_ext_getD (by simp) (fun i hi => (getD_map_range (fun i => l.getD i false) hi).symm)
  rcases S.classify_cases hb hbt with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine ⟨h1, h2, list_ext_getD (by rw [nfBits_length]) (fun i hi => ?_)⟩
    rw [nfBits_getD hi]
    exact h3 i hi
  · exfalso
    set n := l.length with hn'
    set m := b * e % n with hm
    have hc : l.count true = (m + b - n) + (b - m) := by
      rw [hl, List.map_congr_left (fun i hi => h3 i (List.mem_range.mp hi))]
      rw [show (fun i => decide ((0 < b * i % n ∧ b * i % n ≤ m + b - n) ∨
          (m < b * i % n ∧ b * i % n ≤ b))) =
          (fun k => decide ((0 < k ∧ k ≤ m + b - n) ∨ (m < k ∧ k ≤ b))) ∘
            (fun i => b * i % n) from rfl, ← List.map_map,
        (perm_mul_mod (by omega) hbt).map _ |>.count_eq,
        count_two_ioc 0 (m + b - n) m b (by omega) (by omega) (by omega)]
      omega
    omega

/-- ZR-2 (⇒) allgemein: l ist eine Rotation eines Normalformworts mit b = t⁻¹,
b + 1 ≤ m und 2m < n; die Anzahl der V-Blöcke ist 2b. -/
theorem classify (hodd : l.length % 2 = 1) (heven : l.count true % 2 = 0) :
    ∃ b m r, r < l.length ∧ b < l.length ∧ b * t % l.length = 1 ∧ b + 1 ≤ m ∧
      2 * m < l.length ∧ l.rotate r = nfBits l.length b m ∧ l.count true = 2 * b := by
  have hn : 0 < l.length := by have := T.ha; omega
  have hlen : ∀ r, (l.rotate r).length = l.length := fun r => List.length_rotate l r
  have hcnt : ∀ r, (l.rotate r).count true = l.count true :=
    fun r => (List.rotate_perm l r).count_eq true
  have T1 := T.rotate a
  rw [sh_self hn] at T1
  have T2 := T.symm.rotate e
  rw [sh_self hn] at T2
  obtain ⟨b, hb, hbt, h1, h2, h3⟩ :=
    T1.classify_base (by rw [hlen]; exact hodd) (by rw [hcnt]; exact heven) rfl
  obtain ⟨b', hb', hbt', h1', h2', h3'⟩ :=
    T2.classify_base (by rw [hlen]; exact hodd) (by rw [hcnt]; exact heven) rfl
  simp only [hlen] at hb hbt h1 h2 h3 hb' hbt' h1' h2' h3'
  have hbb : b = b' := inv_unique hb hb' hbt hbt'
  subst hbb
  set n := l.length
  have hcount : l.count true = 2 * b := by
    rw [← hcnt a, h3, count_nf hb (by omega) h1]
  -- m + m' = n
  have hsum : b * sh n a e % n + b * sh n e a % n = n := by
    have z : ((b * sh n a e % n + b * sh n e a % n : ℕ) : ZMod n) = 0 := by
      push_cast
      rw [ZMod.natCast_mod, ZMod.natCast_mod]
      push_cast
      rw [sh_zmod hn, sh_zmod hn]
      linear_combination
    have := natmod_of_zmod hn (by rw [z]; simp)
    have hlt : b * sh n a e % n + b * sh n e a % n < 2 * n := by
      have := Nat.mod_lt (b * sh n a e) hn; have := Nat.mod_lt (b * sh n e a) hn; omega
    rcases Nat.lt_or_ge (b * sh n a e % n + b * sh n e a % n) n with h | h
    · rw [Nat.mod_eq_of_lt h] at this; omega
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at this; omega
  rcases Nat.lt_or_ge (2 * (b * sh n a e % n)) n with hm | hm
  · exact ⟨b, _, a, T.ha, hb, hbt, h1, hm, h3, hcount⟩
  · refine ⟨b, _, e, T.he, hb, hbt, h1', ?_, h3', hcount⟩
    omega

end TwoSwapRot

/-! ### ZR-2 (⇐): Normalformwörter haben genau zwei Tausche -/

theorem mod_two {x n : ℕ} (h : x < 2 * n) :
    (x < n ∧ x % n = x) ∨ (n ≤ x ∧ x % n = x - n) := by
  rcases Nat.lt_or_ge x n with h1 | h1
  · exact Or.inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · refine Or.inr ⟨h1, ?_⟩
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

namespace NFParams

variable {n b m t L : ℕ} (P : NFParams n b m t L)
include P

theorem twoSwap : TwoSwapRot (nfBits n b m) t 0 L := by
  have hl := nfBits_length n b m
  have hn := P.n_pos
  have := P.hb; have := P.hbn; have := P.hm1; have := P.hm2
  have hL2 := P.L_ge
  have hLn := P.L_le
  have h01 : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
  have hL1 : (L + 1) % n = L + 1 := Nat.mod_eq_of_lt (by omega)
  refine ⟨by rw [hl]; exact P.htn, by rw [hl]; exact hn, by rw [hl]; exact P.hLn, by omega,
    by rw [hl, h01]; omega, by rw [hl, hL1]; omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nfBits_getD hn]
    simp [nfInd]
  · rw [hl, h01, nfBits_getD (by omega), Nat.mul_one, Nat.mod_eq_of_lt (show b < n by omega)]
    simp only [nfInd, decide_eq_true_eq]
    omega
  · rw [nfBits_getD P.hLn, P.hLm]
    simp only [nfInd, decide_eq_false_iff_not]
    omega
  · rw [hl, hL1, nfBits_getD (by omega), P.succ_pos_mod]
    simp only [nfInd, decide_eq_true_eq]
    omega
  · intro i hi
    have := P.htn
    rw [hl] at hi
    rw [hl, h01, hL1, List.rotate_eq_drop_append_take (by rw [hl]; omega)]
    have hr : i < ((nfBits n b m).drop t ++ (nfBits n b m).take t).length := by
      simp [hl]; omega
    rw [getD_lt hr, rot_get P.htn P.hbt, nfBits_getD hi]
    have hx : b * i % n < n := Nat.mod_lt _ hn
    split_ifs with h1 h2
    · rcases h1 with rfl | rfl
      · rw [Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        simp only [nfInd, decide_eq_true_eq]
        omega
      · rw [P.hLm, Nat.mod_eq_of_lt (show m + 1 < n by omega)]
        simp only [nfInd, decide_eq_true_eq]
        omega
    · rcases h2 with rfl | rfl
      · rw [Nat.mul_one, Nat.mod_eq_of_lt (show b < n by omega),
          Nat.mod_eq_of_lt (show b + 1 < n by omega)]
        simp only [nfInd, decide_eq_false_iff_not]
        omega
      · rw [P.succ_pos_mod, Nat.mod_eq_of_lt (show m + b + 1 < n by omega)]
        simp only [nfInd, decide_eq_false_iff_not]
        omega
    · rw [not_or] at h1 h2
      apply ind_shift hx (by omega)
      · intro h
        exact h1.1 (inj_mod P.hbt hi hn (by rw [h, Nat.mul_zero, Nat.zero_mod]))
      · intro h
        exact h2.1 (inj_mod P.hbt hi (by omega)
          (by rw [h, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]))
      · intro h
        exact h1.2 (inj_mod P.hbt hi P.hLn (by rw [h, P.hLm]))
      · intro h
        exact h2.2 (inj_mod P.hbt hi (by omega) (by rw [h, P.succ_pos_mod]))

end NFParams

/-! ### Keine Läufe UUU oder VVV -/

/-- Zyklisch keine drei gleichen Blöcke hintereinander. -/
def NoRun3 (l : List Bool) : Prop :=
  ∀ i < l.length, ¬ (l.getD i false = l.getD ((i + 1) % l.length) false ∧
    l.getD ((i + 1) % l.length) false = l.getD ((i + 2) % l.length) false)

theorem NoRun3.rotate {l : List Bool} (h : NoRun3 l) (r : ℕ) : NoRun3 (l.rotate r) := by
  intro i hi
  rw [List.length_rotate] at hi ⊢
  have hn : 0 < l.length := by omega
  have hj : (i + r) % l.length < l.length := Nat.mod_lt _ hn
  rw [getD_rot _ _ hi, getD_rot _ _ (Nat.mod_lt _ hn), getD_rot _ _ (Nat.mod_lt _ hn)]
  have e1 : ((i + 1) % l.length + r) % l.length = ((i + r) % l.length + 1) % l.length := by
    apply eq_of_zmod (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
    linear_combination
  have e2 : ((i + 2) % l.length + r) % l.length = ((i + r) % l.length + 2) % l.length := by
    apply eq_of_zmod (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_ofNat]
    linear_combination
  rw [e1, e2]
  exact h _ hj

namespace NFParams

variable {n b m t L : ℕ} (P : NFParams n b m t L)
include P

theorem shift_pos (i k : ℕ) : b * ((i + k) % n) % n = (b * i % n + k * b) % n := by
  have hn := P.n_pos
  apply natmod_of_zmod (Nat.mod_lt _ hn)
  simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_mod]
  linear_combination

/-- ZR-2: Das Normalformwort hat zyklisch weder UUU noch VVV genau dann, wenn n ≤ m + 3b
(Randfall n − m = 3b zulässig). -/
theorem noRun3_iff : NoRun3 (nfBits n b m) ↔ n ≤ m + 3 * b := by
  have hl := nfBits_length n b m
  have hn := P.n_pos
  have := P.hb; have := P.hbn; have := P.hm1; have := P.hm2
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have k0 : m + b + 1 < n := by omega
    have k1 : m + b + 1 + 1 * b < n := by omega
    have k2 : m + b + 1 + 2 * b < 2 * n := by omega
    set i := t * (m + b + 1) % n with hi
    have hin : i < n := Nat.mod_lt _ hn
    have hx : b * i % n = m + b + 1 := by
      refine natmod_of_zmod k0 ?_
      have z := zmod_of_natmod P.hbt
      push_cast at z
      simp only [hi, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
      linear_combination ((m : ZMod n) + b + 1) * z
    apply h i (by rw [hl]; exact hin)
    rw [hl, nfBits_getD hin, nfBits_getD (Nat.mod_lt _ hn), nfBits_getD (Nat.mod_lt _ hn),
      P.shift_pos, P.shift_pos, hx, Nat.mod_eq_of_lt k1]
    have h2 := mod_two k2
    generalize (m + b + 1 + 2 * b) % n = y at h2 ⊢
    simp only [nfInd, decide_eq_decide]
    omega
  · intro hle i hi
    rw [hl] at hi ⊢
    rw [nfBits_getD hi, nfBits_getD (Nat.mod_lt _ hn), nfBits_getD (Nat.mod_lt _ hn),
      P.shift_pos, P.shift_pos]
    have hx : b * i % n < n := Nat.mod_lt _ hn
    generalize b * i % n = x at hx ⊢
    have h1 := mod_two (x := x + 1 * b) (n := n) (by omega)
    have h2 := mod_two (x := x + 2 * b) (n := n) (by omega)
    generalize (x + 1 * b) % n = y1 at h1 ⊢
    generalize (x + 2 * b) % n = y2 at h2 ⊢
    simp only [nfInd, decide_eq_decide]
    omega

end NFParams

/-! ### Eindeutigkeit von m und des Rotationsversatzes -/

theorem sum_eq_n {n x y : ℕ} (hn : 0 < n) (hx : 0 < x) (hxn : x < n) (hyn : y < n)
    (h : ((x + y : ℕ) : ZMod n) = 0) : x + y = n := by
  have := natmod_of_zmod hn (by rw [h]; simp)
  rcases mod_two (x := x + y) (n := n) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · omega
  · rw [h2] at this
    have : x + y - n < n := by omega
    omega

namespace NFParams

variable {n b m t L : ℕ} (P : NFParams n b m t L)
include P

/-- ZR-2: m ist durch das zyklische Wort eindeutig bestimmt. -/
theorem m_unique {m' L' : ℕ} (P' : NFParams n b m' t L') {r : ℕ}
    (h : (nfBits n b m).rotate r = nfBits n b m') : m = m' := by
  have hn := P.n_pos
  have hl := nfBits_length n b m
  have T := P.twoSwap.rotate r
  rw [h, hl] at T
  have T' := P'.twoSwap
  have hL := P.hLn
  have hL' := P'.hLn
  have zL := zmod_of_natmod P.hLm
  have zL' := zmod_of_natmod P'.hLm
  push_cast at zL zL'
  rcases T.unique T' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have z1 := congrArg (fun x : ℕ => (x : ZMod n)) h1
    have z2 := congrArg (fun x : ℕ => (x : ZMod n)) h2
    simp only [sh_zmod hn, Nat.cast_zero] at z1 z2
    have : L' = L := eq_of_zmod hL' hL (by linear_combination z2 - z1)
    rw [← P.hLm, ← P'.hLm, this]
  · exfalso
    have z1 := congrArg (fun x : ℕ => (x : ZMod n)) h1
    have z2 := congrArg (fun x : ℕ => (x : ZMod n)) h2
    simp only [sh_zmod hn, Nat.cast_zero] at z1 z2
    have hm1 := P.hm1
    have hm2 := P.hm2
    have hm2' := P'.hm2
    have := sum_eq_n (x := m) (y := m') hn (by omega) (by omega) (by omega) (by
        push_cast
        linear_combination (-(b : ZMod n)) * z1 + (b : ZMod n) * z2 - zL - zL')
    have := P.hm2; have := P'.hm2
    omega

/-- ZR-1: Der Rotationsversatz mit genau zwei disjunkten Tauschen UV → VU ist eindeutig. -/
theorem offset_unique (hodd : n % 2 = 1) {t' a e : ℕ} (T : TwoSwapRot (nfBits n b m) t' a e) :
    t' = t := by
  have hl := nfBits_length n b m
  have hn := P.n_pos
  have hc := P.count_all
  obtain ⟨b', m', r, -, hb', hbt', -, -, -, hc'⟩ :=
    T.classify (by rw [hl]; exact hodd) (by rw [hc]; omega)
  rw [hl] at hb' hbt'
  have hbb : b' = b := by omega
  subst hbb
  have ht' := T.ht
  rw [hl] at ht'
  apply eq_of_zmod ht' P.htn
  have z := zmod_of_natmod P.hbt
  have z' := zmod_of_natmod hbt'
  push_cast at z z'
  linear_combination (-(t' : ZMod n)) * z + (t : ZMod n) * z'

end NFParams

/-! ### ZR-2: Klassifikation in beiden Richtungen -/

/-- ZR-2 (⇒): Ein zyklisches U/V-Wort ungerader Länge n mit gerader V-Anzahl, U-Mehrheit
(4b < n), ohne UUU und VVV, dessen Rotation um t sich genau durch zwei disjunkte Tausche
UV → VU unterscheidet, ist eine Rotation des Normalformworts zu (n, b, m) mit b = t⁻¹ und
zulässigem m: max(b + 1, n − 3b) ≤ m, 2m < n; dabei 4b < n < 6b. -/
theorem zr2_forward {l : List Bool} {t a e : ℕ} (T : TwoSwapRot l t a e)
    (hodd : l.length % 2 = 1) (heven : l.count true % 2 = 0)
    (hU : 2 * l.count true < l.length) (hR : NoRun3 l) :
    ∃ b m r, r < l.length ∧ b * t % l.length = 1 ∧ 4 * b < l.length ∧ l.length < 6 * b ∧
      b + 1 ≤ m ∧ l.length ≤ m + 3 * b ∧ 2 * m < l.length ∧
      l.rotate r = nfBits l.length b m := by
  obtain ⟨b, m, r, hr, hb, hbt, hm1, hm2, hrot, hc⟩ := T.classify hodd heven
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h] at hbt; simp at hbt
    · exact h
  have hbn : 4 * b < l.length := by omega
  have ht := T.ht
  have P := params_of_inv hb0 hbn hm1 hm2 hbt
  rw [Nat.mod_eq_of_lt ht] at P
  have hR' := hR.rotate r
  rw [hrot] at hR'
  have h3 := P.noRun3_iff.mp hR'
  exact ⟨b, m, r, hr, hbt, hbn, by omega, hm1, h3, hm2, hrot⟩

/-- ZR-2 (⇐): Jedes zulässige Normalformwort hat keine Läufe UUU/VVV, 2b V-Blöcke, und seine
Rotation um t unterscheidet sich genau durch die zwei disjunkten Tausche an 0 und L. -/
theorem zr2_backward {n b m t L : ℕ} (P : NFParams n b m t L) (h : n ≤ m + 3 * b) :
    NoRun3 (nfBits n b m) ∧ TwoSwapRot (nfBits n b m) t 0 L ∧
      (nfBits n b m).count true = 2 * b ∧ n < 6 * b :=
  ⟨P.noRun3_iff.mpr h, P.twoSwap, P.count_all, by have := P.hm2; omega⟩

/-! ### Kontrollfälle -/

/-- n = 23, b = 5, m = 8: Randfall n − m = 3b, zulässig. -/
theorem ctrl_23_5_8_noRun3 : NoRun3 (nfBits 23 5 8) :=
  ctrl_23_5_8.noRun3_iff.mpr (by decide)

theorem ctrl_23_5_7 : NFParams 23 5 7 14 6 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- n = 23, b = 5, m = 7 < n − 3b: das Wort enthält UUU. -/
theorem ctrl_23_5_7_run : ¬ NoRun3 (nfBits 23 5 7) := fun h =>
  absurd (ctrl_23_5_7.noRun3_iff.mp h) (by decide)

end Collatz414
