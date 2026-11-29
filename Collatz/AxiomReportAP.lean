import Collatz.Family
import Collatz.RationalOrbit
import Collatz.Asymptotic
import Collatz.Equivalence414
import Collatz.Mod5Cycle
import Collatz.WfamExclusion
import Collatz.ThreeBlock
import Collatz.LocalSwap
import Collatz.TwoSwap
import Collatz.ManySwap
import Collatz.SwapBasis
import Collatz.ZRGcd
import Collatz.NormalForm
import Collatz.ZRClassify
import Collatz.ZRExclusion
import Collatz.ZRNearCritical
import Collatz.FollowWord
import Collatz.StairSum
import Collatz.ZRJacobi
import Collatz.ZROddLength
import Collatz.ShortcutTransfer

/-!
Axiom-Bericht für AP2–AP5 (Abstandssatz, Wortfamilie, rationaler Umlauf, Asymptotik).
Nicht in Collatz.lean importieren, sondern einzeln ausführen:
  lake env lean Collatz/AxiomReportAP.lean
Erwartet: höchstens [propext, Classical.choice, Quot.sound].
-/

open Collatz414

-- AP1/AP2: legale ganzzahlige Spuren
#print axioms no_early_repeat
-- AP3: reine Wortkombinatorik
#print axioms wfam_marked_unique
#print axioms wfam_rotate_ne
#print axioms wfam_window_unique
-- AP4: rationale affine Umläufe
#print axioms wfam_rational_min
#print axioms wfam_rational_cycle
-- AP5: Asymptotik (rational, ohne Logarithmen)
#print axioms exists_rr_close
#print axioms wfam_asymptotic
-- A6: Conjecture 4.14 ⇔ Terminierung von H
#print axioms conj414_iff_H_terminates
#print axioms conj414_iff_no_forward_minimum
-- Modulo-5-Kriterium (M5-01 bis M5-04)
#print axioms trace_eval5
#print axioms min_cycle_mod5
#print axioms min_cycle_translation
#print axioms no_PQ_cycle
#print axioms no_ABBA_cycle
#check @min_cycle_mod5
#check @no_PQ_cycle
-- AP5-Familie: ganzzahliger Ausschluss
#print axioms wpow_identity
#print axioms wpow_closed_dvd
#print axioms wfam_gap_bound
#print axioms no_wfam_cycle_ellison
#check @wpow_closed_dvd
#check @wfam_gap_bound
#check @no_wfam_cycle_ellison
-- Drei-Block-Satz (DB-1, DB-2)
#print axioms db_gcd
#print axioms no_db_cycle
#check @db_gcd
#check @no_db_cycle
-- Lokale Ersetzung (LE-1 bis LE-3)
#print axioms local_gcd
#print axioms local_no_cycle
#print axioms le3_gcd
#print axioms no_le3_cycle
#check @local_gcd
#check @local_no_cycle
#check @no_le3_cycle
-- Zwei Ersetzungen (ZE-1 bis ZE-3)
#print axioms suffix_val
#print axioms not_M_dvd
#print axioms two_swap_gcd
#print axioms tsE_ne_zero
#print axioms no_two_swap_cycle
#check @suffix_val
#check @two_swap_gcd
#check @tsE_ne_zero
#check @no_two_swap_cycle
-- Nichtauslöschung für beliebig viele Kopien (K1)
#print axioms blocks_val
#print axioms blocks_Nw_ne
#check @blocks_Nw_ne
-- Zwei gleichgerichtete Rotations-Tausche (GT-1 bis GT-5)
#print axioms gt1
#print axioms double_diff
#print axioms rot_gap_dvd
#check @gt1
-- ZR-4
#print axioms gcd_bound_d
#print axioms swap_pair_gcd
#print axioms swap_pair_no_cycle
#check @gcd_bound_d
#check @swap_pair_gcd
#check @swap_pair_no_cycle
-- ZR-3 (Normalform, Schnitt, Determinante)
#print axioms params_of_inv
#print axioms NFParams.word_split
#print axioms NFParams.word_rot
#print axioms NFParams.count_all
#print axioms NFParams.count_cut
#print axioms nf_det
#print axioms nf_cut_counts_det
#print axioms nf_gcd
#print axioms nf_no_cycle
#print axioms ctrl_21_4_9_counts
#check @NFParams.word_split
#check @NFParams.word_rot
#check @nf_det
#check @nf_cut_counts_det
#check @nf_gcd
#check @nf_no_cycle
-- ZR-1/ZR-2 (Klassifikation)
#print axioms SwapData.exists_inv
#print axioms SwapData.classify_cases
#print axioms TwoSwapRot.classify
#print axioms TwoSwapRot.unique
#print axioms TwoSwapRot.rotate
#print axioms NFParams.twoSwap
#print axioms NFParams.noRun3_iff
#print axioms NFParams.m_unique
#print axioms NFParams.offset_unique
#print axioms zr2_forward
#print axioms zr2_backward
#print axioms ctrl_23_5_8_noRun3
#print axioms ctrl_23_5_7_run
#check @TwoSwapRot.classify
#check @NFParams.noRun3_iff
#check @NFParams.m_unique
#check @NFParams.offset_unique
#check @zr2_forward
#check @zr2_backward
-- ZR-5 (Ausschluss unter EllisonBound)
#print axioms nf_no_cycle_quarter
#print axioms nf_no_cycle_ellison
#print axioms nf_no_cycle_ellison'
#print axioms zr5_classified
#check @nf_no_cycle_quarter
#check @nf_no_cycle_ellison'
#check @zr5_classified
-- ZR-6 (fast kritische Familie d = 3)
#print axioms zR_window
#print axioms zR_exists_odd
#print axioms zR_exists_coprime
#print axioms zr6_ne
#print axioms zr6_params
#print axioms zr6_exists
#check @zR_window
#check @zr6_params
#check @zr6_exists
-- Gemeinsames Folgewort, P/Q-Familie
#print axioms eq_of_common_follow
#print axioms height_bound
#print axioms fq_b_ge
#print axioms fq_Q_fix
#print axioms fq_no_cycle_quarter
#print axioms fq_no_cycle_ellison
#check @eq_of_common_follow
#check @height_bound
#check @fq_b_ge
#check @fq_Q_fix
#check @fq_no_cycle_quarter
#check @fq_no_cycle_ellison
-- Treppensumme und Q* (StairSum)
#print axioms nw_eq_stairSum
#print axioms no_cycle_of_stairQ
#print axioms trace_of_dvd
#print axioms stairQ_of_noCycle
#print axioms z6_iff_stairQ
#check @nw_eq_stairSum
#check @no_cycle_of_stairQ
#check @trace_of_dvd
#check @z6_iff_stairQ
#print StairQ
-- Zwei Rotations-Tausche bedingungslos (ZRJacobi)
#print axioms not_dvd_two_pow_odd_add_one
#print axioms nf_no_cycle_all
#print axioms zr_classified_all
#print axioms ex_gap_neg
#print axioms two_swap_no_cycle
#check @not_dvd_two_pow_odd_add_one
#check @nf_no_cycle_all
#check @two_swap_no_cycle
-- Zwei Rotations-Tausche bei jeder ungeraden Blocklänge (ZROddLength)
#print axioms gcd_bound_d_rev
#print axioms swap_pair_gcd_rev
#print axioms TwoSwapRot.compl
#print axioms cnf_no_cycle
#print axioms two_swap_no_cycle_odd_length
#check @cnf_no_cycle
#check @two_swap_no_cycle_odd_length
-- Transfer auf das Shortcut-Paritätswort; Zyklusausschluss unter rStation 218 Kor. 3(c)
-- (ShortcutTransfer, Issue #1). Nur two_swap_no_cycle_218 hat den Literaturparameter.
#print axioms sbits_trace
#print axioms sbits_ex_length
#print axioms sbits_ex_count
#print axioms sbits_ex_rotate
#print axioms sbits_UV_VU_diff
#print axioms shiftMismatch_rotate
#print axioms shiftMismatch_even
#print axioms TwoSwapRot.shortcut_four
#print axioms gcd_dvd_two_of_mod
#print axioms period_reduction
#print axioms not_reach_one
#print axioms two_swap_no_cycle_218
#check @TwoSwapRot.shortcut_four
#check @period_reduction
#check @two_swap_no_cycle_218
#print ShortcutShiftBound218
