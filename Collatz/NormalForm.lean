module

public import Collatz.ZRGcd

set_option linter.style.header false

/-!
# ZR-3: Normalformwörter zweier gleichgerichteter Rotations-Tausche

Parameter: U = B²A (p = 8, q = 5), V = B³A (p = 11, q = 7), b ≥ 1, 4b < n, b + 1 ≤ m, 2m < n.
Block ℓ (0 ≤ ℓ < n) ist V genau dann, wenn x = bℓ mod n in (0, b] ∪ (m, m + b] liegt.

* `NFParams n b m t L`: bt ≡ 1 und bL ≡ m (mod n), t, L < n.
* `params_of_inv`: aus einem Inversen von b entstehen t = t₀ mod n und L = t·m mod n.
* `NFParams.word_split`, `NFParams.word_rot`: Das Normalformwort ist UV·Z·UV·Q, seine
  Rotation um t Blöcke ist VU·Z·VU·Q (genau zwei disjunkte Tausche UV → VU).
* `NFParams.count_all`, `NFParams.count_cut`: insgesamt 2b V-Blöcke; der Schnitt T aus den
  Blöcken 0, …, L − 1 enthält s = 2k + 1 V-Blöcke, k = ⌊bL/n⌋, bL = kn + m.
* `nf_det`: p·q_T = q·p_T + (n − 2m), `nf_cut_counts_det`: i·s − j·r = n − 2m.
* `nf_gcd`: gcd(Δ, N) ∣ 2^(n−2m) + 1 und gcd(Δ, N) ∣ 3^(n−2m) − 1 (n ungerade, gcd(b, n) = 1).
* `nf_no_cycle`: Für n − 2m ∈ {1, 3} ist keine Rotation des Normalformworts ein H-Zyklus.

Ohne EllisonBound und RhinBound. Der kombinatorische Teil ist zusätzlich in reinem Lean-Kern
(ohne Mathlib) gegengeprüft.
-/

@[expose] public section

namespace Collatz414

/-- Blockexpansion: `true ↦ V = B³A`, `false ↦ U = B²A`. -/
def ex : List Bool → List Bool
  | [] => []
  | c :: l => (if c then Vh else Uh) ++ ex l

theorem ex_append (l l' : List Bool) : ex (l ++ l') = ex l ++ ex l' := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [List.cons_append, ex, ih, List.append_assoc]

theorem ex_FT : ex [false, true] = Uh ++ Vh := rfl
theorem ex_TF : ex [true, false] = Vh ++ Uh := rfl

theorem pExp_ex (l : List Bool) : pExp (ex l) = 8 * l.length + 3 * l.count true := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases c
    · change pExp (Uh ++ ex l) = _
      rw [pExp_append, ih, Uh_p]
      simp ; omega
    · change pExp (Vh ++ ex l) = _
      rw [pExp_append, ih, Vh_p]
      simp ; omega

theorem qExp_ex (l : List Bool) : qExp (ex l) = 5 * l.length + 2 * l.count true := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases c
    · change qExp (Uh ++ ex l) = _
      rw [qExp_append, ih, Uh_q]
      simp ; omega
    · change qExp (Vh ++ ex l) = _
      rw [qExp_append, ih, Vh_q]
      simp ; omega

/-- Indikator der beiden V-Intervalle (0, b] ∪ (m, m + b]. -/
def nfInd (b m x : Nat) : Bool := decide ((0 < x ∧ x ≤ b) ∨ (m < x ∧ x ≤ m + b))

/-- Bitfolge der Normalform: Block ℓ ist V genau dann, wenn bℓ mod n in einem V-Intervall liegt. -/
def nfBits (n b m : Nat) : List Bool := (List.range n).map (fun l => nfInd b m (b * l % n))

/-- Normalformwort zu (n, b, m). -/
def nfWord (n b m : Nat) : List Bool := ex (nfBits n b m)

theorem nfBits_length (n b m : Nat) : (nfBits n b m).length = n := by
  simp [nfBits]

theorem nfBits_get (n b m i : Nat) (h : i < (nfBits n b m).length) :
    (nfBits n b m)[i] = nfInd b m (b * i % n) := by
  simp [nfBits]

/-! ### Zählung der V-Blöcke -/

theorem div01 {z n : Nat} (hn : 0 < n) (hz : z < 2 * n) : z / n = if z < n then 0 else 1 := by
  split
  · exact Nat.div_eq_of_lt (by assumption)
  · rw [Nat.div_eq_sub_div hn (by omega), Nat.div_eq_of_lt (by omega)]

/-- Zählfunktion für das Intervall (a, a + b]. -/
def hA (n b a L : Nat) : Nat := (b * L + (n - b - a - 1)) / n

theorem hA_zero {n b a : Nat} (hn : 0 < n) : hA n b a 0 = 0 := by
  unfold hA
  rw [Nat.mul_zero, Nat.zero_add]
  exact Nat.div_eq_of_lt (by omega)

theorem hA_step {n b a : Nat} (L : Nat) (hb : b < n) (ha : a + b + 1 ≤ n) :
    hA n b a (L + 1) = hA n b a L +
      (if a < b * L % n ∧ b * L % n ≤ a + b then 1 else 0) := by
  have hn : 0 < n := by omega
  unfold hA
  have hd := Nat.div_add_mod (b * L) n
  have hx : b * L % n < n := Nat.mod_lt _ hn
  generalize b * L % n = x at hd hx ⊢
  generalize b * L / n = q at hd
  have e1 : b * (L + 1) + (n - b - a - 1) = n * q + (x + b + (n - b - a - 1)) := by
    rw [Nat.mul_succ]; omega
  have e2 : b * L + (n - b - a - 1) = n * q + (x + (n - b - a - 1)) := by omega
  rw [e1, e2, Nat.mul_add_div hn, Nat.mul_add_div hn, div01 hn (by omega), div01 hn (by omega)]
  split <;> split <;> split <;> omega

theorem nf_count_range {n b m : Nat} (hb : b < n) (hm : m + b + 1 ≤ n) (hbm : b < m) (L : Nat) :
    ((List.range L).map (fun l => nfInd b m (b * l % n))).count true =
      hA n b 0 L + hA n b m L := by
  have hn : 0 < n := by omega
  induction L with
  | zero => simp [hA_zero hn]
  | succ L ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih,
      hA_step L hb (by omega), hA_step L hb hm]
    simp only [List.map_cons, List.map_nil, List.count_singleton, nfInd]
    by_cases h0 : 0 < b * L % n ∧ b * L % n ≤ b <;>
      by_cases h1 : m < b * L % n ∧ b * L % n ≤ m + b <;> simp [h0, h1] <;> omega

theorem hA_eval {n b a k r L : Nat} (hn : 0 < n) (hL : b * L = n * k + r) :
    hA n b a L = k + (r + (n - b - a - 1)) / n := by
  unfold hA
  rw [hL, Nat.add_assoc, Nat.mul_add_div hn]

theorem range_map_take (f : Nat → Bool) {L n : Nat} (h : L ≤ n) :
    ((List.range n).map f).take L = (List.range L).map f := by
  apply List.ext_getElem
  · simp ; omega
  · intro i h1 h2
    simp

/-! ### Rotation und Bitvergleich -/

theorem recover {n b t i : Nat} (hbt : b * t % n = 1) (hi : i < n) : t * (b * i % n) % n = i := by
  calc t * (b * i % n) % n = t * (b * i) % n := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = (b * t) * i % n := by rw [← Nat.mul_assoc, Nat.mul_comm t b]
    _ = (b * t % n) * (i % n) % n := Nat.mul_mod _ _ _
    _ = i := by rw [hbt, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hi]

theorem rot_pos {n b t i : Nat} (hbt : b * t % n = 1) :
    b * ((t + i) % n) % n = (b * i % n + 1) % n := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod, hbt, Nat.add_comm]

theorem rot_get {n b m t : Nat} (htn : t < n) (hbt : b * t % n = 1) (i : Nat)
    (h : i < ((nfBits n b m).drop t ++ (nfBits n b m).take t).length) :
    ((nfBits n b m).drop t ++ (nfBits n b m).take t)[i] = nfInd b m ((b * i % n + 1) % n) := by
  have hlen := nfBits_length n b m
  have hi : i < n := by simp [hlen] at h; omega
  rw [List.getElem_append]
  split
  · rename_i h1
    rw [List.getElem_drop, nfBits_get]
    simp only [List.length_drop, hlen] at h1
    rw [← rot_pos (i := i) hbt, Nat.mod_eq_of_lt (show t + i < n by omega)]
  · rename_i h1
    rw [List.getElem_take, nfBits_get]
    simp only [List.length_drop, hlen] at h1 ⊢
    rw [← rot_pos (i := i) hbt]
    have : t + i = (i - (n - t)) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (show i - (n - t) < n by omega)]

theorem inj_mod {n b t i j : Nat} (hbt : b * t % n = 1) (hi : i < n) (hj : j < n)
    (h : b * i % n = b * j % n) : i = j := by
  rw [← recover hbt hi, ← recover hbt hj, h]

theorem ind_shift {n b m x : Nat} (hx : x < n) (hmb : m + b + 1 < n)
    (h0 : x ≠ 0) (h1 : x ≠ b) (h2 : x ≠ m) (h3 : x ≠ m + b) :
    nfInd b m ((x + 1) % n) = nfInd b m x := by
  by_cases hx1 : x + 1 < n
  · rw [Nat.mod_eq_of_lt hx1]
    simp only [nfInd]
    exact decide_eq_decide.mpr (by omega)
  · have e : x + 1 = n := by omega
    rw [e, Nat.mod_self]
    simp only [nfInd]
    exact decide_eq_decide.mpr (by omega)

/-- Parameterbedingungen der Normalform (ZR-2/ZR-3). -/
structure NFParams (n b m t L : Nat) : Prop where
  hb : 0 < b
  hbn : 4 * b < n
  hm1 : b + 1 ≤ m
  hm2 : 2 * m < n
  hbt : b * t % n = 1
  htn : t < n
  hLm : b * L % n = m
  hLn : L < n

namespace NFParams

variable {n b m t L : Nat} (P : NFParams n b m t L)
include P

theorem L_ge : 2 ≤ L := by
  have h := P.hLm
  have := P.hm1
  have := P.hbn
  rcases Nat.lt_or_ge L 2 with hl | hl
  · rcases (show L = 0 ∨ L = 1 by omega) with rfl | rfl
    · rw [Nat.mul_zero, Nat.zero_mod] at h
      omega
    · rw [Nat.mul_one, Nat.mod_eq_of_lt (by omega)] at h
      omega
  · exact hl

theorem succ_pos_mod : b * (L + 1) % n = m + b := by
  have h := P.hLm
  have := P.hm2
  have := P.hbn
  rw [Nat.mul_succ, Nat.add_mod, h, Nat.mod_eq_of_lt (show b < n by omega),
    Nat.mod_eq_of_lt (show m + b < n by omega)]

theorem L_le : L + 2 ≤ n := by
  have h := P.succ_pos_mod
  have := P.hm2
  have := P.hbn
  have := P.hLn
  have := P.hb
  rcases Nat.lt_or_ge (L + 1) n with hl | hl
  · omega
  · have e : L + 1 = n := by omega
    rw [e, Nat.mul_mod_left] at h
    omega

end NFParams

theorem take_two {α : Type} (l : List α) (h : 2 ≤ l.length) :
    l.take 2 = [l[0], l[1]] := by
  match l, h with
  | a :: b :: r, _ => rfl

theorem split4 {α : Type} (l : List α) {L : Nat} (h2 : 2 ≤ L) :
    l = l.take 2 ++ (l.drop 2).take (L - 2) ++ (l.drop L).take 2 ++ l.drop (L + 2) := by
  have e1 : l.take L = l.take 2 ++ (l.drop 2).take (L - 2) := by
    rw [← List.take_add]
    congr 1
    omega
  have e2 : l.drop L = (l.drop L).take 2 ++ l.drop (L + 2) := by
    conv => lhs; rw [← List.take_append_drop 2 (l.drop L)]
    have e3 : (l.drop L).drop 2 = l.drop (L + 2) := by
      rw [List.drop_drop]
    rw [e3]
  calc l = l.take L ++ l.drop L := (List.take_append_drop L l).symm
    _ = _ := by
      rw [e1]
      conv => lhs; rw [e2]
      simp only [List.append_assoc]

theorem take_split {α : Type} (l : List α) {L : Nat} (h2 : 2 ≤ L) :
    l.take L = l.take 2 ++ (l.drop 2).take (L - 2) := by
  rw [← List.take_add]
  congr 1
  omega

namespace NFParams

variable {n b m t L : Nat} (P : NFParams n b m t L)
include P

theorem n_pos : 0 < n := by have := P.hbn; omega

theorem agree (i : Nat) (h1 : i < ((nfBits n b m).drop t ++ (nfBits n b m).take t).length)
    (h2 : i < (nfBits n b m).length)
    (i0 : i ≠ 0) (i1 : i ≠ 1) (iL : i ≠ L) (iL1 : i ≠ L + 1) :
    ((nfBits n b m).drop t ++ (nfBits n b m).take t)[i] = (nfBits n b m)[i] := by
  have hlen := nfBits_length n b m
  have hi : i < n := by omega
  have hn := P.n_pos
  have := P.hm2
  have := P.hbn
  have := P.L_le
  rw [rot_get P.htn P.hbt, nfBits_get]
  apply ind_shift (Nat.mod_lt _ hn) (by omega)
  · intro hx
    apply i0
    exact inj_mod P.hbt hi hn (by rw [hx, Nat.mul_zero, Nat.zero_mod])
  · intro hx
    apply i1
    exact inj_mod P.hbt hi (by omega)
      (by rw [hx, Nat.mul_one, Nat.mod_eq_of_lt (by omega)])
  · intro hx
    apply iL
    exact inj_mod P.hbt hi P.hLn (by rw [hx, P.hLm])
  · intro hx
    apply iL1
    exact inj_mod P.hbt hi (by omega) (by rw [hx, P.succ_pos_mod])

theorem bits_head : (nfBits n b m).take 2 = [false, true] := by
  have hlen := nfBits_length n b m
  have := P.hbn
  have := P.hm1
  have := P.hb
  rw [take_two _ (by omega), nfBits_get, nfBits_get, Nat.mul_zero, Nat.zero_mod, Nat.mul_one,
    Nat.mod_eq_of_lt (show b < n by omega)]
  simp [nfInd] ; omega

theorem bits_cut : ((nfBits n b m).drop L).take 2 = [false, true] := by
  have hlen := nfBits_length n b m
  have := P.hbn
  have := P.hm1
  have := P.hb
  have := P.L_le
  rw [take_two _ (by simp ; omega), List.getElem_drop, List.getElem_drop, nfBits_get,
    nfBits_get]
  simp only [Nat.add_zero]
  rw [P.hLm, P.succ_pos_mod]
  simp [nfInd] ; omega

end NFParams

/-- Die um t rotierte Bitfolge. -/
def rotBits (n b m t : Nat) : List Bool := (nfBits n b m).drop t ++ (nfBits n b m).take t

theorem rotBits_length {n b m t : Nat} (htn : t < n) : (rotBits n b m t).length = n := by
  simp [rotBits, nfBits_length] ; omega

namespace NFParams

variable {n b m t L : Nat} (P : NFParams n b m t L)
include P

theorem rot_head : (rotBits n b m t).take 2 = [true, false] := by
  have hlen := rotBits_length (b := b) (m := m) P.htn
  have := P.hbn
  have := P.hm1
  have := P.hb
  rw [take_two _ (by omega)]
  unfold rotBits
  rw [rot_get P.htn P.hbt, rot_get P.htn P.hbt, Nat.mul_zero, Nat.zero_mod, Nat.zero_add,
    Nat.mul_one, Nat.mod_eq_of_lt (show b < n by omega), Nat.mod_eq_of_lt (show 1 < n by omega),
    Nat.mod_eq_of_lt (show b + 1 < n by omega)]
  simp [nfInd] ; omega

theorem rot_cut : ((rotBits n b m t).drop L).take 2 = [true, false] := by
  have hlen := rotBits_length (b := b) (m := m) P.htn
  have := P.hbn
  have := P.hm1
  have := P.hm2
  have := P.hb
  have := P.L_le
  rw [take_two _ (by simp ; omega), List.getElem_drop, List.getElem_drop]
  unfold rotBits
  rw [rot_get P.htn P.hbt, rot_get P.htn P.hbt]
  simp only [Nat.add_zero]
  rw [P.hLm, P.succ_pos_mod,
    Nat.mod_eq_of_lt (show m + 1 < n by omega), Nat.mod_eq_of_lt (show m + b + 1 < n by omega)]
  simp [nfInd] ; omega

theorem mid_eq :
    ((rotBits n b m t).drop 2).take (L - 2) = ((nfBits n b m).drop 2).take (L - 2) := by
  have hlen := rotBits_length (b := b) (m := m) P.htn
  have hlen' := nfBits_length n b m
  have := P.L_le
  have := P.L_ge
  apply List.ext_getElem
  · simp [hlen, hlen']
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    unfold rotBits
    simp only [List.length_take, List.length_drop] at h1 h2
    apply P.agree <;> omega

theorem tail_eq : (rotBits n b m t).drop (L + 2) = (nfBits n b m).drop (L + 2) := by
  have hlen := rotBits_length (b := b) (m := m) P.htn
  have hlen' := nfBits_length n b m
  have := P.L_le
  have := P.L_ge
  apply List.ext_getElem
  · simp [hlen, hlen']
  · intro i h1 h2
    simp only [List.getElem_drop]
    unfold rotBits
    simp only [List.length_drop] at h1 h2
    apply P.agree <;> omega

end NFParams

namespace NFParams

variable {n b m t L : Nat} (P : NFParams n b m t L)
include P

theorem count_all : (nfBits n b m).count true = 2 * b := by
  have hn := P.n_pos
  have := P.hbn
  have := P.hm1
  have := P.hm2
  unfold nfBits
  rw [nf_count_range (by omega) (by omega) (by omega),
    hA_eval hn (show b * n = n * b + 0 by rw [Nat.mul_comm, Nat.add_zero]),
    hA_eval hn (show b * n = n * b + 0 by rw [Nat.mul_comm, Nat.add_zero]),
    Nat.div_eq_of_lt (show 0 + (n - b - 0 - 1) < n by omega),
    Nat.div_eq_of_lt (show 0 + (n - b - m - 1) < n by omega)]
  omega

theorem cut_eq : b * L = n * (b * L / n) + m := by
  have h := Nat.div_add_mod (b * L) n
  rw [P.hLm] at h
  omega

theorem count_cut : ((nfBits n b m).take L).count true = 2 * (b * L / n) + 1 := by
  have hn := P.n_pos
  have := P.hbn
  have := P.hm1
  have := P.hm2
  have := P.hLn
  unfold nfBits
  rw [range_map_take _ (by omega), nf_count_range (by omega) (by omega) (by omega),
    hA_eval hn P.cut_eq, hA_eval hn P.cut_eq,
    div01 hn (show m + (n - b - 0 - 1) < 2 * n by omega),
    Nat.div_eq_of_lt (show m + (n - b - m - 1) < n by omega)]
  split <;> omega

theorem len_cut : ((nfBits n b m).take L).length = L := by
  have := P.hLn
  simp [nfBits_length] ; omega

end NFParams

/-- Mittelstück und Rest der Zerlegung. -/
def nfMid (n b m L : Nat) : List Bool := ((nfBits n b m).drop 2).take (L - 2)
def nfTail (n b m L : Nat) : List Bool := (nfBits n b m).drop (L + 2)

theorem word_AB (n b m t : Nat) :
    ex ((nfBits n b m).take t) ++ ex ((nfBits n b m).drop t) = nfWord n b m := by
  rw [← ex_append, List.take_append_drop]
  rfl

namespace NFParams

variable {n b m t L : Nat} (P : NFParams n b m t L)
include P

theorem word_split :
    nfWord n b m = [] ++ (Uh ++ Vh) ++ ex (nfMid n b m L) ++ (Uh ++ Vh) ++ ex (nfTail n b m L) := by
  unfold nfWord nfMid nfTail
  conv => lhs; rw [split4 (nfBits n b m) P.L_ge]
  rw [P.bits_head, P.bits_cut, ex_append, ex_append, ex_append, ex_FT]
  simp only [List.nil_append, List.append_assoc]

theorem word_rot :
    ex ((nfBits n b m).drop t) ++ ex ((nfBits n b m).take t) =
      [] ++ (Vh ++ Uh) ++ ex (nfMid n b m L) ++ (Vh ++ Uh) ++ ex (nfTail n b m L) := by
  rw [← ex_append]
  change ex (rotBits n b m t) = _
  unfold nfMid nfTail
  conv => lhs; rw [split4 (rotBits n b m t) P.L_ge]
  rw [P.rot_head, P.rot_cut, P.mid_eq, P.tail_eq, ex_append, ex_append, ex_append, ex_TF]
  simp only [List.nil_append, List.append_assoc]

theorem word_cut : Uh ++ Vh ++ ex (nfMid n b m L) = ex ((nfBits n b m).take L) := by
  unfold nfMid
  rw [take_split _ P.L_ge, P.bits_head, ex_append, ex_FT]

theorem p_word : pExp (nfWord n b m) = 8 * n + 3 * (2 * b) := by
  unfold nfWord
  rw [pExp_ex, nfBits_length, P.count_all]

theorem q_word : qExp (nfWord n b m) = 5 * n + 2 * (2 * b) := by
  unfold nfWord
  rw [qExp_ex, nfBits_length, P.count_all]

theorem p_cut : pExp (Uh ++ Vh ++ ex (nfMid n b m L)) = 8 * L + 3 * (2 * (b * L / n) + 1) := by
  rw [P.word_cut, pExp_ex, P.len_cut, P.count_cut]

theorem q_cut : qExp (Uh ++ Vh ++ ex (nfMid n b m L)) = 5 * L + 2 * (2 * (b * L / n) + 1) := by
  rw [P.word_cut, qExp_ex, P.len_cut, P.count_cut]

end NFParams

/-- Aus einem Inversen t₀ von b modulo n entstehen t = t₀ mod n und L = t·m mod n. -/
theorem params_of_inv {n b m t0 : Nat} (hb : 0 < b) (hbn : 4 * b < n) (hm1 : b + 1 ≤ m)
    (hm2 : 2 * m < n) (ht0 : b * t0 % n = 1) :
    NFParams n b m (t0 % n) (t0 % n * m % n) := by
  have hn : 0 < n := by omega
  have hbt : b * (t0 % n) % n = 1 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    exact ht0
  refine ⟨hb, hbn, hm1, hm2, hbt, Nat.mod_lt _ hn, ?_, Nat.mod_lt _ hn⟩
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hbt, Nat.one_mul,
    Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]


/-! ### ZR-3: Anschluss an ZR-4 -/

/-- Determinante des Schnitts: p·q_T = q·p_T + (n − 2m). -/
theorem nf_det {n b m t L : Nat} (P : NFParams n b m t L) :
    pExp (nfWord n b m) * qExp (Uh ++ Vh ++ ex (nfMid n b m L)) =
      qExp (nfWord n b m) * pExp (Uh ++ Vh ++ ex (nfMid n b m L)) + (n - 2 * m) := by
  rw [P.p_word, P.q_word, P.p_cut, P.q_cut]
  have hL := P.cut_eq
  have h2m : 2 * m ≤ n := by have := P.hm2; omega
  generalize b * L / n = k at hL ⊢
  have hLz : (b : ℤ) * L = n * k + m := by exact_mod_cast hL
  zify [h2m]
  linear_combination (-2 : ℤ) * hLz

/-- ZR-3 in Blockzahlen: T hat L Blöcke, davon s = 2k + 1 V; mit i = n − 2b, j = 2b,
r = L − s gilt i·s − j·r = n − 2m. -/
theorem nf_cut_counts_det {n b m t L : Nat} (P : NFParams n b m t L) :
    ((nfBits n b m).take L).length = L ∧
      ((nfBits n b m).take L).count true = 2 * (b * L / n) + 1 ∧
      (nfBits n b m).count true = 2 * b ∧
      ((n : ℤ) - 2 * b) * (2 * (b * L / n : ℕ) + 1) -
        2 * b * ((L : ℤ) - (2 * (b * L / n : ℕ) + 1)) = (n : ℤ) - 2 * m := by
  refine ⟨P.len_cut, P.count_cut, P.count_all, ?_⟩
  have hL := P.cut_eq
  generalize b * L / n = k at hL ⊢
  have hLz : (b : ℤ) * L = n * k + m := by exact_mod_cast hL
  linear_combination (-2 : ℤ) * hLz

theorem nf_even {n b m t L : Nat} (P : NFParams n b m t L) : Even (pExp (nfWord n b m)) := by
  rw [P.p_word]
  exact ⟨4 * n + 3 * b, by omega⟩

theorem nf_odd {n b m t L : Nat} (P : NFParams n b m t L) (hodd : n % 2 = 1) :
    Odd (qExp (nfWord n b m)) := by
  rw [P.q_word]
  exact ⟨(5 * n + 4 * b) / 2, by omega⟩

theorem nf_gcd_of_params {n b m t L : Nat} (P : NFParams n b m t L) (hodd : n % 2 = 1) :
    gcd ((2 : ℤ) ^ pExp (nfWord n b m) - 3 ^ qExp (nfWord n b m)) (Nw (nfWord n b m) : ℤ) ∣
        2 ^ (n - 2 * m) + 1 ∧
      gcd ((2 : ℤ) ^ pExp (nfWord n b m) - 3 ^ qExp (nfWord n b m)) (Nw (nfWord n b m) : ℤ) ∣
        3 ^ (n - 2 * m) - 1 := by
  have h := swap_pair_gcd (ex ((nfBits n b m).take t)) (ex ((nfBits n b m).drop t)) []
    (ex (nfMid n b m L)) (ex (nfTail n b m L)) (n - 2 * m)
    ((word_AB n b m t).trans P.word_split) P.word_rot
    (by rw [word_AB]; exact nf_even P) (by rw [word_AB]; exact nf_odd P hodd)
    (by rw [word_AB]; exact nf_det P)
  rw [word_AB] at h
  exact h

/-- ZR-3/ZR-4 für die Normalform: gcd(Δ, N) ∣ 2^(n−2m) + 1 und ∣ 3^(n−2m) − 1. -/
theorem nf_gcd (n b m : Nat) (hb : 0 < b) (hbn : 4 * b < n) (hm1 : b + 1 ≤ m)
    (hm2 : 2 * m < n) (hodd : n % 2 = 1) (hcop : Nat.Coprime b n) :
    gcd ((2 : ℤ) ^ pExp (nfWord n b m) - 3 ^ qExp (nfWord n b m)) (Nw (nfWord n b m) : ℤ) ∣
        2 ^ (n - 2 * m) + 1 ∧
      gcd ((2 : ℤ) ^ pExp (nfWord n b m) - 3 ^ qExp (nfWord n b m)) (Nw (nfWord n b m) : ℤ) ∣
        3 ^ (n - 2 * m) - 1 := by
  obtain ⟨t0, -, ht0⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega)
  exact nf_gcd_of_params (params_of_inv hb hbn hm1 hm2 ht0) hodd

/-- ZR-4 für die Normalform, d = n − 2m ∈ {1, 3}: keine Rotation ist ein H-Zyklus. -/
theorem nf_no_cycle (n b m : Nat) (hb : 0 < b) (hbn : 4 * b < n) (hm1 : b + 1 ≤ m)
    (hm2 : 2 * m < n) (hcop : Nat.Coprime b n) (hd : n - 2 * m = 1 ∨ n - 2 * m = 3)
    (r s : ℕ) : ¬ Trace ((nfWord n b m).rotate r) s s := by
  obtain ⟨t0, -, ht0⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega)
  have P := params_of_inv hb hbn hm1 hm2 ht0
  have hodd : n % 2 = 1 := by omega
  rw [← word_AB n b m (t0 % n)]
  exact swap_pair_no_cycle (ex ((nfBits n b m).take (t0 % n)))
    (ex ((nfBits n b m).drop (t0 % n))) [] (ex (nfMid n b m (t0 % n * m % n)))
    (ex (nfTail n b m (t0 % n * m % n))) (n - 2 * m) hd
    ((word_AB n b m _).trans P.word_split) P.word_rot
    (by rw [word_AB]; exact nf_even P) (by rw [word_AB]; exact nf_odd P hodd)
    (by rw [word_AB]; exact nf_det P) r s

/-! ### Kontrollfälle -/

theorem ctrl_21_4_9 : NFParams 21 4 9 16 18 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem ctrl_21_4_9_counts : ((nfBits 21 4 9).take 18).count true = 7 ∧
    ((nfBits 21 4 9).take 18).count false = 11 := by decide

theorem ctrl_21_4_10 : NFParams 21 4 10 16 13 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem ctrl_23_5_8 : NFParams 23 5 8 14 20 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem ctrl_23_5_11 : NFParams 23 5 11 14 16 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end Collatz414
