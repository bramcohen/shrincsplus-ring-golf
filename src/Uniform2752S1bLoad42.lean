import Mathlib.Tactic.Eval
import Uniform2752S1bLoad42Data

/-! `C5+.2` load-slab verification for `q = 42` (`4` hoisted `decide +kernel` declarations
covering all `3` widths `k = 0, 1, 2`, `8` endpoints, and `36` dates `j < 36`). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load42
open Finset FirstCover Contacts Batch MiddleBand
open _root_.Short2755.Primary.RootGame.Alias29.Paths
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Fast
private def slotSpec : List (Nat × Nat × Nat) := eval% CheckLoadFast.decSpec "O'vP#yP%wP'^Q#aQ%_Q'#R#.R%dR'cS#*S%fS'eT#'T%%T'$U#1U%0U'/V#5V%4V'3W#;W%|W'{X#9X%8X'7Y#DZ#A[#?[%>['=]$#]%~]'}^#i^%h^'g_#L`#Ia#Ga%Fa'Ed$&d&%d($e#ne%me'lf#Tg#Qh#Oh%Nh'Mq$)q&(q('r#sr%rr'qs#]t#Yu#Wu%Vu'U"
private def slotEJData : List (List Nat) := eval% CheckLoadFast.decRLE ")%3&2$1(.)*7!)%6&5$4(1).7!)%9&8$7(4)17!)%?&>$=(:)77!)%D&C$B(A)@7!)%O&N$M(L)K7!)%Z&Y$X(W)V7!)%f&e$d(c)b7!&%)%($'$..*8!&%,%+$*$1..8!&%0%/$.$4.18!&%6%5$4$:.78!&%?%>$=$A.@8!&%J%I$H$L.K8!&%U%T$S$W.V8!&%a%`$_$c.b8!#%&$%$$$..*9!#%)$($'$1..9!#%,$+$*$4.19!#%3$2$1$:.79!#%<$;$:$A.@9!#%G$F$E$L.K9!#%R$Q$P$W.V9!#%^$]$[$c.b9"

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

private def ratesList : List Nat := [43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,63,64,65,66,67,76,77,78,79,80]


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
theorem front_ok : CheckFrontFast.checkFrontLoad 42 capsQ slotSplits rateSpecs = true := by
  decide +kernel

/-- Hoisted decl 2/4: all `3 × 8` `(k, e)` selection checks (0 `SelTab` files). -/
theorem sel_ok :
    CheckSelFast.checkSelLoad 42 Wave.cap42 Contacts.Sieve.Small.FirstBooks.Q42.u
      Contacts.Sieve.Small.FirstBooks.Q42.d cellDataOf CheckLoadFast.endpointsList = true := by
  decide +kernel

/-- Hoisted decl 3/4: all `3 × 8` `(k, e)` transport checks. -/
theorem trans_ok : CheckTransFast.checkTransLoad 42 cellDataOf CheckLoadFast.endpointsList = true := by
  decide +kernel

/-- Hoisted decl 4/4: all `3 × 8 × 36` concrete budgets, sides, caps, and front dispatch. -/
theorem concrete_and_dispatch_ok :
    (CheckConcreteFast.checkConcreteLoad 42 cellDataOf earlyOf middleOf CheckLoadFast.endpointsList &&
      CheckLoadFast.slotsMatchRates slotTable rateSpecs) &&
      CheckLoadFast.checkDispatchLoad 42 cellDataOf slotTable slotOfEJ = true := by
  decide +kernel

theorem tables_all (k : Fin 3) :
    (cellDataOf k).Tables k 42 Wave.cap42 Contacts.Sieve.Small.FirstBooks.Q42.u
      Contacts.Sieve.Small.FirstBooks.Q42.d (earlyOf k) (middleOf k) :=
  CheckLoadFast.tables_of_load caps_K wave_valid cyclic_book words_complete
    front_ok sel_ok trans_ok concrete_and_dispatch_ok k (by fin_cases k <;> decide +kernel)

theorem first_retained (k : Fin 3) :
    W k 42 * ((∑ j ∈ range 26, prob 42 (fun a r =>
      deepAt j k 42 a r ∧ MiddleBand.allowed (MiddleBand.physical k 42) a r)) +
        spillS (Event.width k) 42) ≤ firstPrice k 42 :=
  (cellDataOf k).first_bound_of_tables (by decide) (by decide) (tables_all k)

theorem middle_retained (k : Fin 3) :
    W k 42 * (∑ j ∈ Ico 26 36, prob 42 (fun a r =>
      deepAt j k 42 a r ∧ MiddleBand.allowed (MiddleBand.physical k 42) a r)) ≤
      midPrice k 42 :=
  (cellDataOf k).middle_bound_of_tables (by decide) (by decide) (tables_all k)

#print axioms front_ok
#print axioms sel_ok
#print axioms trans_ok
#print axioms concrete_and_dispatch_ok
#print axioms first_retained
#print axioms middle_retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load42
