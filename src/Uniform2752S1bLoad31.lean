import Mathlib.Tactic.Eval
import Uniform2752S1bLoad31Data

/-! `C5+.2` load-slab verification for `q = 31` (`4` hoisted `decide +kernel` declarations
covering all `3` widths `k = 0, 1, 2`, `8` endpoints, and `36` dates `j < 36`). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load31
open Finset FirstCover Contacts Batch MiddleBand
open _root_.Short2755.Primary.RootGame.Alias29.Paths
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Fast
private def slotSpec : List (Nat × Nat × Nat) := eval% CheckLoadFast.decSpec "D'^E#bE%`E'_F#fF%eF'#G#.G%hG'gH#*I#'I%%I'$J#1J%0J'/K#5K%4K'3L#;L%jL'iM#9M%8M'7N#DO#AP#?P%>P'=Q#mQ%lQ'kS#LT#IU#GU%FU'EX#qX%pX'oZ#T[#Q]#O]%N]'Mf#uf%tf'sh#]i#Yj#Wj%Vj'U"
private def slotEJData : List (List Nat) := eval% CheckLoadFast.decRLE ")%1&0$/(.)*7!)%4&3$2(/).7!)%7&6$5(2)/7!)%=&<$;(8)57!)%B&A$@(?)>7!)%J&I$H(G)F7!)%R&Q$P(O)N7!)%Z&Y$X(W)V7!#%&%%$$$..*8!#%)%($'$/..8!#%,%+$*$2./8!#%1%0$/$8.58!#%:%9$8$?.>8!#%E%D$C$G.F8!#%M%L$K$O.N8!#%U%T$S$W.V8!#%&$%$$$..*9!#%)$($'$/..9!#%,$+$*$2./9!#%1$0$/$8.59!#%:$9$8$?.>9!#%E$D$C$G.F9!#%M$L$K$O.N9!#%U$T$S$W.V9"

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

private def ratesList : List Nat := [32,33,34,35,36,37,38,39,40,41,42,43,44,45,47,48,49,52,54,55,56,65,67,68,69]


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
theorem front_ok : CheckFrontFast.checkFrontLoad 31 capsQ slotSplits rateSpecs = true := by
  decide +kernel

/-- Hoisted decl 2/4: all `3 × 8` `(k, e)` selection checks (0 `SelTab` files). -/
theorem sel_ok :
    CheckSelFast.checkSelLoad 31 Wave.cap31 Contacts.Sieve.Small.FirstBooks.Q31.u
      Contacts.Sieve.Small.FirstBooks.Q31.d cellDataOf CheckLoadFast.endpointsList = true := by
  decide +kernel

/-- Hoisted decl 3/4: all `3 × 8` `(k, e)` transport checks. -/
theorem trans_ok : CheckTransFast.checkTransLoad 31 cellDataOf CheckLoadFast.endpointsList = true := by
  decide +kernel

/-- Hoisted decl 4/4: all `3 × 8 × 36` concrete budgets, sides, caps, and front dispatch. -/
theorem concrete_and_dispatch_ok :
    (CheckConcreteFast.checkConcreteLoad 31 cellDataOf earlyOf middleOf CheckLoadFast.endpointsList &&
      CheckLoadFast.slotsMatchRates slotTable rateSpecs) &&
      CheckLoadFast.checkDispatchLoad 31 cellDataOf slotTable slotOfEJ = true := by
  decide +kernel

theorem tables_all (k : Fin 3) :
    (cellDataOf k).Tables k 31 Wave.cap31 Contacts.Sieve.Small.FirstBooks.Q31.u
      Contacts.Sieve.Small.FirstBooks.Q31.d (earlyOf k) (middleOf k) :=
  CheckLoadFast.tables_of_load caps_K wave_valid cyclic_book words_complete
    front_ok sel_ok trans_ok concrete_and_dispatch_ok k (by fin_cases k <;> decide +kernel)

theorem first_retained (k : Fin 3) :
    W k 31 * ((∑ j ∈ range 26, prob 31 (fun a r =>
      deepAt j k 31 a r ∧ MiddleBand.allowed (MiddleBand.physical k 31) a r)) +
        spillS (Event.width k) 31) ≤ firstPrice k 31 :=
  (cellDataOf k).first_bound_of_tables (by decide) (by decide) (tables_all k)

theorem middle_retained (k : Fin 3) :
    W k 31 * (∑ j ∈ Ico 26 36, prob 31 (fun a r =>
      deepAt j k 31 a r ∧ MiddleBand.allowed (MiddleBand.physical k 31) a r)) ≤
      midPrice k 31 :=
  (cellDataOf k).middle_bound_of_tables (by decide) (by decide) (tables_all k)

#print axioms front_ok
#print axioms sel_ok
#print axioms trans_ok
#print axioms concrete_and_dispatch_ok
#print axioms first_retained
#print axioms middle_retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load31
