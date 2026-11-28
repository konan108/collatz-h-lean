module

public import Collatz.SwapFamilies

set_option linter.style.header false

/-!
# Allgemeiner Mehrfachtausch (A3, Arbeitsauftrag MS-01 bis MS-04)

U und V werden aus einer gemeinsamen Tokenliste gebildet: `lit c` steht in beiden Wörtern
für denselben Buchstaben c, `sw i j` steht in U für T i und in V für T j
(T true = AB, T false = BA). Zwischenwörter sind beliebig, Orientierungen unabhängig.

* `multi_swap_not_dvd` (rein arithmetisch): Unterscheidet sich mindestens ein Tauschblock,
  dann gilt ¬ (2^p + 3^q) ∣ N(U) − N(V).
* `no_closed_multi_swap`: Dann ist U ++ V kein geschlossenes H-Wort (für jeden Startwert).
* `two_swaps_no_cycle'`: Satz 2 als Spezialfall.

Beweis (keine globale Größenschranke): Aus (P+Q)·c = N(U) − N(V) entstehen an jedem
Schnitt ganzzahlige Werte d mit P_t·d' = Q_t·d + δ_t (Ganzzahligkeit über
Teilerfremdheit von 2^· und 3^·). Buchstaben erhalten das Vorzeichen; an Tauschstellen gilt
32d' = 27d + δ mit |δ| ≤ 1, also ebenfalls Vorzeichenerhalt, und d = 0 ist dort bei δ ≠ 0
unmöglich. Anfangswert c, Endwert −c: Widerspruch.
Ohne Rhin, ohne `native_decide`, ohne `cycle_length_ge_568`.
-/

@[expose] public section

namespace Collatz414

/-! ### Tokens -/

inductive Tok
  | lit : Bool → Tok
  | sw : Bool → Bool → Tok

/-- Beitrag zu U. -/
def Tok.u : Tok → List Bool
  | lit c => [c]
  | sw i _ => T i

/-- Beitrag zu V. -/
def Tok.v : Tok → List Bool
  | lit c => [c]
  | sw _ j => T j

/-- Tatsächlich abweichender Tauschblock. -/
def Tok.isDiff : Tok → Bool
  | lit _ => false
  | sw i j => i != j

def uw : List Tok → List Bool
  | [] => []
  | t :: ts => t.u ++ uw ts

def vw : List Tok → List Bool
  | [] => []
  | t :: ts => t.v ++ vw ts

def anyDiff : List Tok → Bool
  | [] => false
  | t :: ts => t.isDiff || anyDiff ts

theorem tok_p (t : Tok) : pExp t.v = pExp t.u := by
  cases t <;> simp [Tok.u, Tok.v, pExp_T]

theorem tok_q (t : Tok) : qExp t.v = qExp t.u := by
  cases t <;> simp [Tok.u, Tok.v, qExp_T]

theorem uv_p : ∀ ts : List Tok, pExp (vw ts) = pExp (uw ts)
  | [] => rfl
  | t :: ts => by simp only [uw, vw, pExp_append, tok_p t, uv_p ts]

theorem uv_q : ∀ ts : List Tok, qExp (vw ts) = qExp (uw ts)
  | [] => rfl
  | t :: ts => by simp only [uw, vw, qExp_append, tok_q t, uv_q ts]

/-! ### Lokaler Schritt: Vorzeichenerhalt -/

theorem tok_step (t : Tok) {d d₁ : ℤ}
    (h : 2 ^ pExp t.u * d₁ = 3 ^ qExp t.u * d + ((Nw t.v : ℤ) - Nw t.u)) :
    (0 < d → 0 < d₁) ∧ (d < 0 → d₁ < 0) ∧ (d = 0 → t.isDiff = false ∧ d₁ = 0) := by
  cases t with
  | lit c =>
    cases c <;> simp [Tok.u, Tok.v, Tok.isDiff, pExp, qExp] at h ⊢ <;> omega
  | sw i j =>
    have e1 : pExp (Tok.sw i j).u = 5 := pExp_T i
    have e2 : qExp (Tok.sw i j).u = 3 := qExp_T i
    rw [e1, e2] at h
    have h32 : (2:ℤ) ^ 5 = 32 := by norm_num
    have h27 : (3:ℤ) ^ 3 = 27 := by norm_num
    rw [h32, h27] at h
    have h' : (32:ℤ) * d₁ = 27 * d + ((Nw (T j) : ℤ) - Nw (T i)) := h
    rw [Nw_T_int i, Nw_T_int j] at h'
    cases i <;> cases j <;> simp [Tok.isDiff, ind] at h' ⊢ <;> omega

/-! ### Kette der Schnittwerte -/

theorem chain : ∀ (ts : List Tok) (d e : ℤ),
    2 ^ pExp (uw ts) * e = 3 ^ qExp (uw ts) * d + ((Nw (vw ts) : ℤ) - Nw (uw ts)) →
    (0 < d → 0 < e) ∧ (d < 0 → e < 0) ∧ (d = 0 → anyDiff ts = false ∧ e = 0)
  | [], d, e, h => by
    simp [uw, vw, pExp, qExp, Nw, anyDiff] at h ⊢
    omega
  | t :: ts, d, e, h => by
    have hp := tok_p t
    have hQ' := uv_q ts
    have hN : (Nw (vw (t :: ts)) : ℤ) - Nw (uw (t :: ts))
        = 3 ^ qExp (uw ts) * ((Nw t.v : ℤ) - Nw t.u)
          + 2 ^ pExp t.u * ((Nw (vw ts) : ℤ) - Nw (uw ts)) := by
      simp only [uw, vw, numerator_append, hp, hQ']
      push_cast
      ring
    have hPe : pExp (uw (t :: ts)) = pExp t.u + pExp (uw ts) := by
      simp only [uw, pExp_append]
    have hQe : qExp (uw (t :: ts)) = qExp t.u + qExp (uw ts) := by
      simp only [uw, qExp_append]
    rw [hN, hPe, hQe, pow_add, pow_add] at h
    -- Ganzzahligkeit des nächsten Schnittwerts
    have hcop : IsCoprime ((2:ℤ) ^ pExp t.u) ((3:ℤ) ^ qExp (uw ts)) :=
      IsCoprime.pow ⟨-1, 1, by norm_num⟩
    have hdvd0 : (2:ℤ) ^ pExp t.u
        ∣ 3 ^ qExp (uw ts) * (3 ^ qExp t.u * d + ((Nw t.v : ℤ) - Nw t.u)) :=
      ⟨2 ^ pExp (uw ts) * e - ((Nw (vw ts) : ℤ) - Nw (uw ts)), by linear_combination -h⟩
    obtain ⟨d₁, hd₁⟩ := hcop.dvd_of_dvd_mul_left hdvd0
    have hstep : 2 ^ pExp t.u * d₁ = 3 ^ qExp t.u * d + ((Nw t.v : ℤ) - Nw t.u) := hd₁.symm
    have hPpos : (0:ℤ) < 2 ^ pExp t.u := by positivity
    have hrest : 2 ^ pExp (uw ts) * e
        = 3 ^ qExp (uw ts) * d₁ + ((Nw (vw ts) : ℤ) - Nw (uw ts)) := by
      have hm : (2:ℤ) ^ pExp t.u * (2 ^ pExp (uw ts) * e)
          = 2 ^ pExp t.u * (3 ^ qExp (uw ts) * d₁ + ((Nw (vw ts) : ℤ) - Nw (uw ts))) := by
        linear_combination h + (3:ℤ) ^ qExp (uw ts) * hd₁
      exact mul_left_cancel₀ hPpos.ne' hm
    obtain ⟨s1, s2, s3⟩ := tok_step t hstep
    obtain ⟨r1, r2, r3⟩ := chain ts d₁ e hrest
    refine ⟨fun hd => r1 (s1 hd), fun hd => r2 (s2 hd), fun hd => ?_⟩
    obtain ⟨hdt, hd1⟩ := s3 hd
    obtain ⟨hdr, he⟩ := r3 hd1
    exact ⟨by simp [anyDiff, hdt, hdr], he⟩

/-! ### Hauptsatz und Zykluskorollar -/

theorem multi_swap_not_dvd (ts : List Tok) (hd : anyDiff ts = true) :
    ¬ ((2:ℤ) ^ pExp (uw ts) + 3 ^ qExp (uw ts)) ∣ ((Nw (uw ts) : ℤ) - Nw (vw ts)) := by
  rintro ⟨c, hc⟩
  have h : 2 ^ pExp (uw ts) * (-c)
      = 3 ^ qExp (uw ts) * c + ((Nw (vw ts) : ℤ) - Nw (uw ts)) := by
    linear_combination hc
  obtain ⟨h1, h2, h3⟩ := chain ts c (-c) h
  rcases lt_trichotomy c 0 with hneg | hz | hpos
  · have := h2 hneg
    omega
  · have := (h3 hz).1
    simp [hd] at this
  · have := h1 hpos
    omega

theorem no_closed_multi_swap (ts : List Tok) (hd : anyDiff ts = true) {x : ℕ}
    (h : Trace (uw ts ++ vw ts) x x) : False :=
  multi_swap_not_dvd ts hd (half_cycle_dvd h (uv_p ts).symm (uv_q ts).symm)

/-! ### Satz 2 als Spezialfall -/

theorem uw_append : ∀ a b : List Tok, uw (a ++ b) = uw a ++ uw b
  | [], _ => rfl
  | t :: a, b => by simp [uw, uw_append a b]

theorem vw_append : ∀ a b : List Tok, vw (a ++ b) = vw a ++ vw b
  | [], _ => rfl
  | t :: a, b => by simp [vw, vw_append a b]

theorem uw_lits : ∀ w : List Bool, uw (w.map Tok.lit) = w
  | [] => rfl
  | c :: w => by simp [uw, Tok.u, uw_lits w]

theorem vw_lits : ∀ w : List Bool, vw (w.map Tok.lit) = w
  | [] => rfl
  | c :: w => by simp [vw, Tok.v, vw_lits w]

theorem anyDiff_append : ∀ a b : List Tok, anyDiff (a ++ b) = (anyDiff a || anyDiff b)
  | [], _ => by simp [anyDiff]
  | t :: a, b => by simp [anyDiff, anyDiff_append a b, Bool.or_assoc]

theorem anyDiff_lits : ∀ w : List Bool, anyDiff (w.map Tok.lit) = false
  | [] => rfl
  | c :: w => by simp [anyDiff, Tok.isDiff, anyDiff_lits w]

/-- Tokenliste zu Satz 2: C · (T i | T ¬i) · M · (T j | T ¬j) · D. -/
def twoSwapToks (C M D : List Bool) (i j : Bool) : List Tok :=
  C.map Tok.lit ++ (Tok.sw i (!i) :: (M.map Tok.lit ++ (Tok.sw j (!j) :: D.map Tok.lit)))

theorem two_swaps_no_cycle' (C M D : List Bool) (i j : Bool) {x : ℕ}
    (h : Trace (swap2 C M D i j ++ swap2 C M D (!i) (!j)) x x) : False := by
  have hu : uw (twoSwapToks C M D i j) = swap2 C M D i j := by
    simp [twoSwapToks, uw_append, uw, uw_lits, Tok.u, swap2]
  have hv : vw (twoSwapToks C M D i j) = swap2 C M D (!i) (!j) := by
    simp [twoSwapToks, vw_append, vw, vw_lits, Tok.v, swap2]
  have hd : anyDiff (twoSwapToks C M D i j) = true := by
    cases i <;> simp [twoSwapToks, anyDiff_append, anyDiff, anyDiff_lits, Tok.isDiff]
  apply no_closed_multi_swap (twoSwapToks C M D i j) hd (x := x)
  rw [hu, hv]
  exact h

end Collatz414
