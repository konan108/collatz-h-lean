import Collatz.Recurrence
import Collatz.FourPair
import Collatz.ThreePair
import Collatz.Telescope
import Collatz.GapEllison
import Collatz.OnePairWeak
import Collatz.TwoPairWeak
import Collatz.InnerSwap
import Collatz.CutCertificate
import Collatz.Christoffel
import Collatz.MultiSwap
import Collatz.SwapFamilies
import Collatz.A1Count
import Collatz.Termination
import Collatz.OrbitMinima
import Collatz.CycleEquation
import Collatz.EntropyCumulative
import Collatz.RhinCycle
import Collatz.ShortCycle
import Collatz.HeightPropFloor
import Collatz.HeightPropCycle
import Collatz.HeightPropBig
import Collatz.HeightPropUniq
import Collatz.HeightPropGap
import Collatz.EvertseRoute

/-!
Axiom-Bericht. Nicht in Collatz.lean importieren, sondern einzeln ausführen:
  lake env lean Collatz/AxiomReport.lean
Erwartet: höchstens [propext, Classical.choice, Quot.sound]; kein native_decide mehr
(alle früheren Zertifikate auf decide +kernel umgestellt). RhinBound, SixthGap, QuarterGap
und EllisonBound sind Hypothesen (def … : Prop), keine Axiome, und erscheinen daher hier nicht.
Stand 28.11.2026: CutK5, BlockSwapGeneral, OrbitCounting, NextMinimum archiviert.
-/

open Collatz414

-- Wortkomplexität, Nachbar- und Blocktausch
#print axioms words_distinct
#print axioms no_closed_traces_ABR_BAR
#print axioms block_swap_identity
#print axioms no_closed_traces_ABjR_BjAR
#print axioms block_swap_lt_cube
#print axioms closed_min_bound

-- Zählschranken und Terminierungsreduktion
#print axioms kraft
#print axioms survivor_count
#print axioms entropy_count
#print axioms survivor_count_orbits
#print axioms entropy_count_orbits
#print axioms biorbit_min_mod
#print axioms biorbit_min_mod24
#print axioms H_injective
#print axioms termination_iff_no_forward_minimum
#print axioms orbit_periodic_or_injective
#print axioms injective_orbit_tendsto

-- Zyklusgleichung, kumulative Zählung, Rhin-Schritt, Zykluslänge
#print axioms trace_affine
#print axioms numerator_append
#print axioms closed_trace_equation
#print axioms closed_gap_pos
#print axioms closed_trace_dvd
#print axioms forward_min_count_cumulative
#print axioms biorbit_min_mod_pos
#print axioms cycle_min_rhin
#print axioms trace_prod_bound
#print axioms cycle_length_ge_568

-- A1 (endliche Binomialschranke)
#print axioms shell_min_count
#print axioms forward_min_shell_count

-- Tausch-Paket: Halbzyklen, Raster, allgemeiner Mehrfachtausch, Christoffel, Schnitte
#print axioms two_swaps_no_cycle
#print axioms raster_no_cycle
#print axioms multi_swap_not_dvd
#print axioms no_closed_multi_swap
#print axioms two_swaps_no_cycle'
#print axioms no_christoffel_cycle
#print axioms pow_root
#print axioms no_balanced_cycle
#print axioms cut_diff_elim
#print axioms signPres_iff
#print axioms cyclic_cut_contradiction
#print axioms no_closed_of_cut_certificate
#print axioms no_closed_of_cut_size
#print axioms no_closed_mixed_ABB_ABBBABBBAB
#print axioms affine_word_neg_of_neg
#print axioms inner_swap_not_repr
#print axioms inner_swap_signPres
#print axioms inner_swap_not_dvd
#print axioms no_closed_inner_swap
#print axioms inner_swap_358_pair

-- Laufpaare unter Lückenhypothesen
#print axioms noHCycleAB_weak
#print axioms noOnePairCycle_weak
#print axioms noHCycle2_weak
#print axioms noTwoPairCycle_weak
#print axioms closed_cntA_lt
#print axioms quarter_to_sixth
#print axioms noHCycleAB_quarter
#print axioms quarterSmall
#print axioms ellison_quarter
#print axioms noHCycle2_ellison
#print axioms noHCycleAB_ellison
#print axioms telT_le
#print axioms telescope_pair_bound
#print axioms telescope_cycle
#print axioms telescope_a_lt_b
#print axioms threeSmall
#print axioms noThreePairCycle
#print axioms ellison_fiveSixth
#print axioms noThreePairCycle_ellison
#print axioms fourSmall
#print axioms noFourPairCycle
#print axioms ellison_gap1720
#print axioms noFourPairCycle_ellison

-- Frühe Wiederkehr (E1, E2)
#print axioms two_sided_dvd
#print axioms two_sided_gap
#print axioms no_early_repeat
#print axioms wfam_two_a_lt_b

-- Höhenfortpflanzung (H1–H4, Talschranke; RhinBound1987 nur als Hypothese)
#print axioms Collatz414.cycle_nat_bound
#print axioms Collatz414.valley_floor
#print axioms Collatz414.valley_floor0
#print axioms Collatz414.cycle_long_run_bound_M
#print axioms Collatz414.no_cycle_of_long_runs
#print axioms Collatz414.no_cycle_of_long_runs_q
#print axioms Collatz414.blocks_of_word
#print axioms Collatz414.no_cycle_blocks
#print axioms Collatz414.cycle_word_blocks
#print axioms Collatz414.no_H_cycle_of_long_runs
#print axioms Collatz414.big_of_bounds
#print axioms Collatz414.bigEnough_of_K0
#print axioms Collatz414.bigEnough_q6_h2
#print axioms Collatz414.bigEnough_q12_h4
#print axioms Collatz414.no_H_cycle_of_K0
#print axioms Collatz414.longGap_of_all_long
#print axioms Collatz414.no_H_cycle_of_all_long
#print axioms Collatz414.blocksWord_inj
#print axioms Collatz414.cycle_word_blocks_pos
#print axioms Collatz414.no_H_cycle_canon
#print axioms Collatz414.blocksWord_split
#print axioms Collatz414.rot_blocks
#print axioms Collatz414.longGap_rotate
#print axioms Collatz414.no_H_cycle_word
#print axioms Collatz414.valley_at_long_run
#print axioms Collatz414.cycle_valley_bound
#print axioms Collatz414.longGap_or_short_window
#print axioms Collatz414.six_m_le_K0
#print axioms Collatz414.longGap_K0_long_run
#print axioms Collatz414.H_cycle_has_short_window
#print axioms Collatz414.evertse_trace
#print axioms Collatz414.cycle_bound_of_evertseH
#print axioms Collatz414.evertsePos_chain_bound
