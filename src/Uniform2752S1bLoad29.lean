import Mathlib.Tactic.Eval
import Uniform2752S1bLoad29Data

/-! `C5+.2` load-slab verification for `q = 29` (`4` hoisted `decide +kernel` declarations
covering all `3` widths `k = 0, 1, 2`, `8` endpoints, and `36` dates `j < 36`). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load29
open Finset FirstCover Contacts Batch MiddleBand
open _root_.Short2755.Primary.RootGame.Alias29.Paths
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Fast
private def slotSpec : List (Nat × Nat × Nat) := eval% CheckLoadFast.decSpec "B'SC#VC%TC'#D#ZD%YD'XE#+E%^E']F#'F%%F'$G#/G%.G',H#3H%2H'1I#:J#7J%6J'5L#@M#=M%<M';O#aO%`O'_Q#FR#CR%BR'AV#eV%dV'cX#LY#IY%HY'Gd#id%hd'gf#Rg#Og%Ng'M"
private def slotEJData : List (List Nat) := eval% CheckLoadFast.decRLE "&%0&/$./*7!&%3&2$1/.7!&%6&5$4/17!&%:&9$8/77!&%>&=$</;7!&%E&D$C/B7!&%L&K$J/I7!&%S&R$Q/P7!#%&%%$$$..*8!#%)%($'$1..8!#%,%+$*$4.18!#%3%2$1$8.78!#%:%9$8$<.;8!#%A%@$?$C.B8!#%H%G$F$J.I8!#%O%N$M$Q.P8!#%&$%$$$..*9!#%)$($'$1..9!#%,$+$*$4.19!#%3$2$1$8.79!#%:$9$8$<.;9!#%A$@$?$C.B9!#%H$G$F$J.I9!#%O$N$M$Q.P9"

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

private def ratesList : List Nat := [30,31,32,33,34,35,36,37,38,40,41,43,45,46,50,52,53,63,65,66]


private def slotTable : List (Nat × Nat × Nat) :=
  slotSpec.map fun p => (p.1, p.2.1, fronts.getD p.2.2 0)

private def rateSpecs : List (Nat × List (Nat × Nat) × List (Nat × Nat × Nat)) :=
  CheckLoadFast.buildRateSpecs ratesList slotTable

private def slotOfEJ (k : Fin 3) : List (List Nat) :=
  match k.val with
  | 0 => slotEJData.take 8
  | 1 => (slotEJData.drop 8).take 8
  | _ => slotEJData.drop 16

/-- Hoisted decl 1/4: all `b = false` front rates via `partialArr` + `univMenuAll`. -/
theorem front_ok : CheckFrontFast.checkFrontLoad 29 capsQ slotSplits rateSpecs = true := by
  decide +kernel

/-- Hoisted decl 2/4: all `3 × 8` `(k, e)` selection checks (0 `SelTab` files). -/
theorem sel_ok :
    CheckSelFast.checkSelLoad 29 Wave.cap29 Contacts.Sieve.Small.FirstBooks.Q29.u
      Contacts.Sieve.Small.FirstBooks.Q29.d cellDataOf CheckLoadFast.endpointsList = true := by
  decide +kernel

/-- Hoisted decl 3/4: all `3 × 8` `(k, e)` transport checks. -/
theorem trans_ok : CheckTransFast.checkTransLoad 29 cellDataOf CheckLoadFast.endpointsList = true := by
  decide +kernel

/-- Hoisted decl 4/4: all `3 × 8 × 36` concrete budgets, sides, caps, and front dispatch. -/
theorem concrete_and_dispatch_ok :
    (CheckConcreteFast.checkConcreteLoad 29 cellDataOf earlyOf middleOf CheckLoadFast.endpointsList &&
      CheckLoadFast.slotsMatchRates slotTable rateSpecs) &&
      CheckLoadFast.checkDispatchLoad 29 cellDataOf slotTable slotOfEJ = true := by
  decide +kernel

theorem tables_all (k : Fin 3) :
    (cellDataOf k).Tables k 29 Wave.cap29 Contacts.Sieve.Small.FirstBooks.Q29.u
      Contacts.Sieve.Small.FirstBooks.Q29.d (earlyOf k) (middleOf k) :=
  CheckLoadFast.tables_of_load caps_K wave_valid cyclic_book words_complete
    front_ok sel_ok trans_ok concrete_and_dispatch_ok k (by fin_cases k <;> decide +kernel)

theorem first_retained (k : Fin 3) :
    W k 29 * ((∑ j ∈ range 26, prob 29 (fun a r =>
      deepAt j k 29 a r ∧ MiddleBand.allowed (MiddleBand.physical k 29) a r)) +
        spillS (Event.width k) 29) ≤ firstPrice k 29 :=
  (cellDataOf k).first_bound_of_tables (by decide) (by decide) (tables_all k)

theorem middle_retained (k : Fin 3) :
    W k 29 * (∑ j ∈ Ico 26 36, prob 29 (fun a r =>
      deepAt j k 29 a r ∧ MiddleBand.allowed (MiddleBand.physical k 29) a r)) ≤
      midPrice k 29 :=
  (cellDataOf k).middle_bound_of_tables (by decide) (by decide) (tables_all k)

#print axioms front_ok
#print axioms sel_ok
#print axioms trans_ok
#print axioms concrete_and_dispatch_ok
#print axioms first_retained
#print axioms middle_retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load29
