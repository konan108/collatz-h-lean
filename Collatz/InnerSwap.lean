module

public import Collatz.CutCertificate
public import Collatz.SwapFamilies
public import Collatz.A1Count

set_option linter.style.header false

/-!
# Innentausch AZB ↔ BZA (A3, Auftrag I1 bis I5)

Für jedes Wort Z (auch Z = []) seien U = A·Z·B und V = B·Z·A, P = 2^p(U), Q = 3^q(U),
D = N(U) − N(V). Mit p = 2^p(Z), q = 3^q(Z), N = N(Z) gilt P = 32p, Q = 27q und
D = 12N + 4p − 3q (ungerade).

* I1 `affine_word_neg_of_neg`: Aus u < 0 und 2^p(w)·v = 3^q(w)·u + N(w) folgt v < 0.
* I3 `inner_swap_not_repr`: ¬ Repr P Q D, also |D| ≠ P·r + Q·s für alle r, s ∈ ℕ.
* I4 `inner_swap_signPres`, `inner_swap_signPres_neg`, `inner_swap_not_dvd`,
  `no_closed_inner_swap`: kein geschlossenes Wort U ++ V, für jedes Z und jeden Startwert.
* I5 `inner_swap_358_gap`, `inner_swap_358_pair`: für Z mit 51 A und 126 B gilt P > Q, und der
  Übergang U → V bzw. V → U erfüllt `SignPres (pairL ..) (pairR ..) (pairK ..)`.

Ohne Rhin, ohne `native_decide`.
-/

@[expose] public section

namespace Collatz414

/-! ### I1: Negativität bleibt entlang affiner Wortgleichungen erhalten -/

theorem affine_word_neg_of_neg (w : List Bool) : ∀ {u v : ℤ}, u < 0 →
    2 ^ pExp w * v = 3 ^ qExp w * u + Nw w → v < 0 := by
  induction w with
  | nil =>
    intro u v hu h
    simp [pExp, qExp, Nw] at h
    omega
  | cons c T ih =>
    intro u v hu h
    cases c with
    | true =>
      simp only [pExp, qExp, Nw] at h
      push_cast at h
      have e1 : (2:ℤ) ^ (2 + pExp T) = 4 * 2 ^ pExp T := by ring
      have e2 : (3:ℤ) ^ (1 + qExp T) = 3 * 3 ^ qExp T := by ring
      rw [e1, e2] at h
      have hcop : IsCoprime ((2:ℤ) ^ 2) ((3:ℤ) ^ qExp T) := IsCoprime.pow ⟨-1, 1, by norm_num⟩
      have hdvd : (2:ℤ) ^ 2 ∣ 3 ^ qExp T * (3 * u) :=
        ⟨2 ^ pExp T * v - Nw T, by linear_combination -h⟩
      obtain ⟨z, hz⟩ := hcop.dvd_of_dvd_mul_left hdvd
      norm_num at hz
      have hz0 : z < 0 := by omega
      have h' : (4:ℤ) * (2 ^ pExp T * v) = 4 * (3 ^ qExp T * z + Nw T) := by
        linear_combination h + (3:ℤ) ^ qExp T * hz
      exact ih hz0 (mul_left_cancel₀ (by norm_num) h')
    | false =>
      simp only [pExp, qExp, Nw] at h
      push_cast at h
      have e1 : (2:ℤ) ^ (3 + pExp T) = 8 * 2 ^ pExp T := by ring
      have e2 : (3:ℤ) ^ (2 + qExp T) = 9 * 3 ^ qExp T := by ring
      rw [e1, e2] at h
      have hcop : IsCoprime ((2:ℤ) ^ 3) ((3:ℤ) ^ qExp T) := IsCoprime.pow ⟨-1, 1, by norm_num⟩
      have hdvd : (2:ℤ) ^ 3 ∣ 3 ^ qExp T * (9 * u + 1) :=
        ⟨2 ^ pExp T * v - Nw T, by linear_combination -h⟩
      obtain ⟨z, hz⟩ := hcop.dvd_of_dvd_mul_left hdvd
      norm_num at hz
      have hz0 : z < 0 := by omega
      have h' : (8:ℤ) * (2 ^ pExp T * v) = 8 * (3 ^ qExp T * z + Nw T) := by
        linear_combination h + (3:ℤ) ^ qExp T * hz
      exact ih hz0 (mul_left_cancel₀ (by norm_num) h')

/-! ### I2: Faktoren und Zähler -/

theorem pU (Z : List Bool) : pExp ([true] ++ Z ++ [false]) = pExp Z + 5 := by
  have a : pExp [true] = 2 := rfl
  have b : pExp [false] = 3 := rfl
  rw [pExp_append, pExp_append, a, b]
  omega

theorem pV (Z : List Bool) : pExp ([false] ++ Z ++ [true]) = pExp Z + 5 := by
  have a : pExp [false] = 3 := rfl
  have b : pExp [true] = 2 := rfl
  rw [pExp_append, pExp_append, a, b]
  omega

theorem qU (Z : List Bool) : qExp ([true] ++ Z ++ [false]) = qExp Z + 3 := by
  have a : qExp [true] = 1 := rfl
  have b : qExp [false] = 2 := rfl
  rw [qExp_append, qExp_append, a, b]
  omega

theorem qV (Z : List Bool) : qExp ([false] ++ Z ++ [true]) = qExp Z + 3 := by
  have a : qExp [false] = 2 := rfl
  have b : qExp [true] = 1 := rfl
  rw [qExp_append, qExp_append, a, b]
  omega

theorem nwU (Z : List Bool) :
    (Nw ([true] ++ Z ++ [false]) : ℤ) = 36 * Nw Z + 4 * 2 ^ pExp Z := by
  have a1 : Nw [true] = 0 := rfl
  have a2 : Nw [false] = 1 := rfl
  have a3 : pExp [true] = 2 := rfl
  have a4 : qExp [false] = 2 := rfl
  simp only [numerator_append, pExp_append, a1, a2, a3, a4]
  push_cast
  ring

theorem nwV (Z : List Bool) :
    (Nw ([false] ++ Z ++ [true]) : ℤ) = 24 * Nw Z + 3 * 3 ^ qExp Z := by
  have a1 : Nw [true] = 0 := rfl
  have a2 : Nw [false] = 1 := rfl
  have a3 : pExp [false] = 3 := rfl
  have a4 : qExp [true] = 1 := rfl
  simp only [numerator_append, pExp_append, a1, a2, a3, a4]
  push_cast
  ring

theorem inner_swap_D (Z : List Bool) :
    (Nw ([true] ++ Z ++ [false]) : ℤ) - Nw ([false] ++ Z ++ [true])
      = 12 * Nw Z + 4 * 2 ^ pExp Z - 3 * 3 ^ qExp Z := by
  rw [nwU, nwV]
  ring

theorem pow3_odd_int (n : ℕ) : (3:ℤ) ^ n % 2 = 1 := by
  have h8 := pow3_mod8 n
  have h : ((3 ^ n : ℕ) : ℤ) % 2 = 1 := by omega
  exact_mod_cast h

theorem inner_swap_D_ne (Z : List Bool) :
    (Nw ([true] ++ Z ++ [false]) : ℤ) - Nw ([false] ++ Z ++ [true]) ≠ 0 := by
  rw [inner_swap_D]
  have := pow3_odd_int (qExp Z)
  omega

/-! ### I3: Nichtdarstellbarkeit -/

theorem inner_swap_not_repr (Z : List Bool) :
    ¬ Repr (2 ^ pExp ([true] ++ Z ++ [false])) (3 ^ qExp ([true] ++ Z ++ [false]))
      ((Nw ([true] ++ Z ++ [false]) : ℤ) - Nw ([false] ++ Z ++ [true])) := by
  rintro ⟨r, s, hrs⟩
  rw [inner_swap_D, pU, qU] at hrs
  have eP : (2:ℤ) ^ (pExp Z + 5) = 32 * 2 ^ pExp Z := by ring
  have eQ : (3:ℤ) ^ (qExp Z + 3) = 27 * 3 ^ qExp Z := by ring
  rw [eP, eQ] at hrs
  have hp0 : (0:ℤ) < 2 ^ pExp Z := by positivity
  have hq0 : (0:ℤ) < 3 ^ qExp Z := by positivity
  have hN0 : (0:ℤ) ≤ Nw Z := by positivity
  have hqodd := pow3_odd_int (qExp Z)
  have hc3 : IsCoprime (3:ℤ) (4 * 2 ^ pExp Z) := by
    have h : IsCoprime (3:ℤ) ((2:ℤ) ^ (pExp Z + 2)) :=
      IsCoprime.pow_right (⟨1, -1, by norm_num⟩ : IsCoprime (3:ℤ) 2)
    rwa [show (2:ℤ) ^ (pExp Z + 2) = 4 * 2 ^ pExp Z by ring] at h
  have hc4 : IsCoprime (4:ℤ) (3 * 3 ^ qExp Z) := by
    have h : IsCoprime ((2:ℤ) ^ 2) ((3:ℤ) ^ (qExp Z + 1)) :=
      IsCoprime.pow (⟨-1, 1, by norm_num⟩ : IsCoprime (2:ℤ) 3)
    rwa [show (2:ℤ) ^ 2 = 4 by norm_num,
      show (3:ℤ) ^ (qExp Z + 1) = 3 * 3 ^ qExp Z by ring] at h
  have hD : (12:ℤ) * Nw Z + 4 * 2 ^ pExp Z - 3 * 3 ^ qExp Z ≠ 0 := by omega
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · -- D < 0: |D| < Q erzwingt s = 0, dann wäre |D| gerade
    rw [abs_of_neg hneg] at hrs
    have hs0 : (s : ℤ) = 0 := by
      by_contra hs
      have hs1 : (1:ℤ) ≤ s := by omega
      have h1 : 27 * 3 ^ qExp Z ≤ 27 * 3 ^ qExp Z * (s : ℤ) := by nlinarith
      have h2 : (0:ℤ) ≤ 32 * 2 ^ pExp Z * (r : ℤ) := by positivity
      linarith
    rw [hs0] at hrs
    have hpar : (3:ℤ) * 3 ^ qExp Z
        = 2 * (2 * 2 ^ pExp Z + 6 * Nw Z + 16 * (2 ^ pExp Z * (r : ℤ))) := by
      linear_combination hrs
    omega
  · -- D > 0: Kongruenzen liefern eine verbotene affine Gleichung für Z
    rw [abs_of_pos hpos] at hrs
    have h12 : 12 * (Nw Z : ℤ) = 4 * 2 ^ pExp Z * (8 * r - 1) + 3 * 3 ^ qExp Z * (9 * s + 1) := by
      linear_combination hrs
    have h3 : (3:ℤ) ∣ (4 * 2 ^ pExp Z) * (8 * r - 1) :=
      ⟨4 * Nw Z - 3 ^ qExp Z * (9 * s + 1), by linear_combination -h12⟩
    obtain ⟨y, hy⟩ := hc3.dvd_of_dvd_mul_left h3
    have h4 : (4:ℤ) ∣ (3 * 3 ^ qExp Z) * (9 * s + 1) :=
      ⟨3 * Nw Z - 2 ^ pExp Z * (8 * r - 1), by linear_combination -h12⟩
    obtain ⟨x, hx⟩ := hc4.dvd_of_dvd_mul_left h4
    have hx1 : 1 ≤ x := by omega
    have hy1 : 1 ≤ y := by omega
    have hN : 12 * (Nw Z : ℤ) = 12 * (2 ^ pExp Z * y + 3 ^ qExp Z * x) := by
      linear_combination h12 + 4 * 2 ^ pExp Z * hy + 3 * 3 ^ qExp Z * hx
    have hN' := mul_left_cancel₀ (by norm_num : (12:ℤ) ≠ 0) hN
    have hneg := affine_word_neg_of_neg Z (u := -x) (v := y) (by omega)
      (by linear_combination -hN')
    omega

/-! ### I4: Vorzeichenerhalt und Zyklusausschluss -/

theorem inner_swap_signPres (Z : List Bool) :
    SignPres (2 ^ pExp ([true] ++ Z ++ [false])) (3 ^ qExp ([true] ++ Z ++ [false]))
      ((Nw ([true] ++ Z ++ [false]) : ℤ) - Nw ([false] ++ Z ++ [true])) :=
  (signPres_iff (by positivity) (by positivity) (inner_swap_D_ne Z)).mpr (inner_swap_not_repr Z)

theorem repr_neg_iff {L R K : ℤ} : Repr L R (-K) ↔ Repr L R K := by
  simp only [Repr, abs_neg]

theorem inner_swap_signPres_neg (Z : List Bool) :
    SignPres (2 ^ pExp ([true] ++ Z ++ [false])) (3 ^ qExp ([true] ++ Z ++ [false]))
      (-((Nw ([true] ++ Z ++ [false]) : ℤ) - Nw ([false] ++ Z ++ [true]))) :=
  (signPres_iff (by positivity) (by positivity) (neg_ne_zero.mpr (inner_swap_D_ne Z))).mpr
    (fun h => inner_swap_not_repr Z (repr_neg_iff.mp h))

theorem inner_swap_not_dvd (Z : List Bool) :
    ¬ ((2:ℤ) ^ pExp ([true] ++ Z ++ [false]) + 3 ^ qExp ([true] ++ Z ++ [false])) ∣
      ((Nw ([true] ++ Z ++ [false]) : ℤ) - Nw ([false] ++ Z ++ [true])) := by
  rintro ⟨c, hc⟩
  apply inner_swap_not_repr Z
  have hPQ : (0:ℤ) < 2 ^ pExp ([true] ++ Z ++ [false]) + 3 ^ qExp ([true] ++ Z ++ [false]) := by
    positivity
  refine ⟨|c|.toNat, |c|.toNat, ?_⟩
  rw [Int.toNat_of_nonneg (abs_nonneg c), hc, abs_mul, abs_of_pos hPQ]
  ring

/-- Für jedes Z (auch Z = []) und jeden Startwert ist A·Z·B·B·Z·A nicht geschlossen. -/
theorem no_closed_inner_swap (Z : List Bool) {x : ℕ}
    (h : Trace (([true] ++ Z ++ [false]) ++ ([false] ++ Z ++ [true])) x x) : False := by
  have hp : pExp ([true] ++ Z ++ [false]) = pExp ([false] ++ Z ++ [true]) := by
    rw [pU, pV]
  have hq : qExp ([true] ++ Z ++ [false]) = qExp ([false] ++ Z ++ [true]) := by
    rw [qU, qV]
  exact inner_swap_not_dvd Z (half_cycle_dvd h hp hq)

/-! ### I5: Zusammensetzung (104, 254), Halbwörter mit 52 A und 127 B -/

theorem inner_swap_358_exps (Z : List Bool) (hA : Z.count true = 51) (hB : Z.count false = 126) :
    pExp ([true] ++ Z ++ [false]) = 485 ∧ qExp ([true] ++ Z ++ [false]) = 306 := by
  have hl := count_true_add_false Z
  have h1 := pExp_eq Z
  have h2 := qExp_eq Z
  rw [pU, qU]
  omega

set_option exponentiation.threshold 600 in
theorem inner_swap_358_gap (Z : List Bool) (hA : Z.count true = 51) (hB : Z.count false = 126) :
    (3:ℤ) ^ qExp ([true] ++ Z ++ [false]) < 2 ^ pExp ([true] ++ Z ++ [false]) := by
  obtain ⟨e1, e2⟩ := inner_swap_358_exps Z hA hB
  rw [e1, e2]
  norm_num

theorem signPres_scale {P Q K : ℤ} (hh : 0 < P - Q) (hP0 : 0 < P) (hQ0 : 0 < Q) (hK : K ≠ 0)
    (hn : ¬ Repr P Q K) : SignPres ((P - Q) * P) ((P - Q) * Q) ((P - Q) * K) := by
  refine signPres_of_not_repr (mul_pos hh hP0) (mul_pos hh hQ0) (mul_ne_zero hh.ne' hK) ?_
  rintro ⟨r, s, hrs⟩
  apply hn
  refine ⟨r, s, ?_⟩
  rw [abs_mul, abs_of_pos hh] at hrs
  have : (P - Q) * |K| = (P - Q) * (P * r + Q * s) := by linear_combination hrs
  exact mul_left_cancel₀ hh.ne' this

/-- Übergang U → V und V → U in der Form von `CutCertificate`. -/
theorem inner_swap_358_pair (Z : List Bool) (hA : Z.count true = 51)
    (hB : Z.count false = 126) :
    SignPres (pairL ([true] ++ Z ++ [false]) ([false] ++ Z ++ [true]))
        (pairR ([true] ++ Z ++ [false]) ([false] ++ Z ++ [true]))
        (pairK ([true] ++ Z ++ [false]) ([false] ++ Z ++ [true])) ∧
      SignPres (pairL ([false] ++ Z ++ [true]) ([true] ++ Z ++ [false]))
        (pairR ([false] ++ Z ++ [true]) ([true] ++ Z ++ [false]))
        (pairK ([false] ++ Z ++ [true]) ([true] ++ Z ++ [false])) := by
  have hgap := inner_swap_358_gap Z hA hB
  have hp : pExp ([false] ++ Z ++ [true]) = pExp ([true] ++ Z ++ [false]) := by rw [pU, pV]
  have hq : qExp ([false] ++ Z ++ [true]) = qExp ([true] ++ Z ++ [false]) := by rw [qU, qV]
  have hD0 := inner_swap_D_ne Z
  have hnr := inner_swap_not_repr Z
  have hh : (0:ℤ) < 2 ^ pExp ([true] ++ Z ++ [false]) - 3 ^ qExp ([true] ++ Z ++ [false]) := by
    linarith
  have hP0 : (0:ℤ) < 2 ^ pExp ([true] ++ Z ++ [false]) := by positivity
  have hQ0 : (0:ℤ) < 3 ^ qExp ([true] ++ Z ++ [false]) := by positivity
  constructor
  · have eL : pairL ([true] ++ Z ++ [false]) ([false] ++ Z ++ [true])
        = (2 ^ pExp ([true] ++ Z ++ [false]) - 3 ^ qExp ([true] ++ Z ++ [false]))
          * 2 ^ pExp ([true] ++ Z ++ [false]) := by
      simp only [pairL, hp]
    have eR : pairR ([true] ++ Z ++ [false]) ([false] ++ Z ++ [true])
        = (2 ^ pExp ([true] ++ Z ++ [false]) - 3 ^ qExp ([true] ++ Z ++ [false]))
          * 3 ^ qExp ([true] ++ Z ++ [false]) := by
      simp only [pairR, hp, hq]
    have eK : pairK ([true] ++ Z ++ [false]) ([false] ++ Z ++ [true])
        = (2 ^ pExp ([true] ++ Z ++ [false]) - 3 ^ qExp ([true] ++ Z ++ [false]))
          * (-((Nw ([true] ++ Z ++ [false]) : ℤ) - Nw ([false] ++ Z ++ [true]))) := by
      simp only [pairK, hp, hq]
      ring
    rw [eL, eR, eK]
    exact signPres_scale hh hP0 hQ0 (neg_ne_zero.mpr hD0) (fun h => hnr (repr_neg_iff.mp h))
  · have eL : pairL ([false] ++ Z ++ [true]) ([true] ++ Z ++ [false])
        = (2 ^ pExp ([true] ++ Z ++ [false]) - 3 ^ qExp ([true] ++ Z ++ [false]))
          * 2 ^ pExp ([true] ++ Z ++ [false]) := by
      simp only [pairL, hp, hq]
    have eR : pairR ([false] ++ Z ++ [true]) ([true] ++ Z ++ [false])
        = (2 ^ pExp ([true] ++ Z ++ [false]) - 3 ^ qExp ([true] ++ Z ++ [false]))
          * 3 ^ qExp ([true] ++ Z ++ [false]) := by
      simp only [pairR, hq]
    have eK : pairK ([false] ++ Z ++ [true]) ([true] ++ Z ++ [false])
        = (2 ^ pExp ([true] ++ Z ++ [false]) - 3 ^ qExp ([true] ++ Z ++ [false]))
          * ((Nw ([true] ++ Z ++ [false]) : ℤ) - Nw ([false] ++ Z ++ [true])) := by
      simp only [pairK, hp, hq]
      ring
    rw [eL, eR, eK]
    exact signPres_scale hh hP0 hQ0 hD0 hnr

end Collatz414
