import Mathlib.Tactic.Eval
import Uniform2752S1bLoad38Data

/-! `C5+.2` load-slab verification for `q = 38` (`4` hoisted `decide +kernel` declarations
covering all `3` widths `k = 0, 1, 2`, `8` endpoints, and `36` dates `j < 36`). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load38
open Finset FirstCover Contacts Batch MiddleBand
open _root_.Short2755.Primary.RootGame.Alias29.Paths
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Fast
private def slotSpec : List (Nat × Nat × Nat) := eval% CheckLoadFast.decSpec "K'vL#yL%wL'^M#aM%_M'#N#.N%dN'cO#*O%fO'eP#'P%%P'$Q#1Q%0Q'/R#5R%4R'3S#;S%|S'{T#9T%8T'7U#DV#AW#?W%>W'=X$#X%~X'}Y#iY%hY'gZ#L[#I]#G]%F]'E`$&`&%`($a#na%ma'lb#Tc#Qd#Od%Nd'Mm$)m&(m('n#sn%rn'qo#]p#Yq#Wq%Vq'U"
private def slotEJData : List (List Nat) := eval% CheckLoadFast.decRLE ")%3&2$1(.)*7!)%6&5$4(1).7!)%9&8$7(4)17!)%?&>$=(:)77!)%D&C$B(A)@7!)%O&N$M(L)K7!)%Z&Y$X(W)V7!)%f&e$d(c)b7!&%)%($'$..*8!&%,%+$*$1..8!&%0%/$.$4.18!&%6%5$4$:.78!&%?%>$=$A.@8!&%J%I$H$L.K8!&%U%T$S$W.V8!&%a%`$_$c.b8!#%&$%$$$..*9!#%)$($'$1..9!#%,$+$*$4.19!#%3$2$1$:.79!#%<$;$:$A.@9!#%G$F$E$L.K9!#%R$Q$P$W.V9!#%^$]$[$c.b9"

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

private def ratesList : List Nat := [39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,59,60,61,62,63,72,73,74,75,76]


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
theorem front_ok : CheckFrontFast.checkFrontLoad 38 capsQ slotSplits rateSpecs = true := by
  decide +kernel

/-- Hoisted decl 2/4: all `3 × 8` `(k, e)` selection checks (0 `SelTab` files). -/
theorem sel_ok :
    CheckSelFast.checkSelLoad 38 Wave.cap38 Contacts.Sieve.Small.FirstBooks.Q38.u
      Contacts.Sieve.Small.FirstBooks.Q38.d cellDataOf CheckLoadFast.endpointsList = true := by
  decide +kernel

/-- Hoisted decl 3/4: all `3 × 8` `(k, e)` transport checks. -/
theorem trans_ok : CheckTransFast.checkTransLoad 38 cellDataOf CheckLoadFast.endpointsList = true := by
  decide +kernel

/-- Hoisted decl 4/4: all `3 × 8 × 36` concrete budgets, sides, caps, and front dispatch. -/
theorem concrete_and_dispatch_ok :
    (CheckConcreteFast.checkConcreteLoad 38 cellDataOf earlyOf middleOf CheckLoadFast.endpointsList &&
      CheckLoadFast.slotsMatchRates slotTable rateSpecs) &&
      CheckLoadFast.checkDispatchLoad 38 cellDataOf slotTable slotOfEJ = true := by
  decide +kernel

theorem tables_all (k : Fin 3) :
    (cellDataOf k).Tables k 38 Wave.cap38 Contacts.Sieve.Small.FirstBooks.Q38.u
      Contacts.Sieve.Small.FirstBooks.Q38.d (earlyOf k) (middleOf k) :=
  CheckLoadFast.tables_of_load caps_K wave_valid cyclic_book words_complete
    front_ok sel_ok trans_ok concrete_and_dispatch_ok k (by fin_cases k <;> decide +kernel)

theorem first_retained (k : Fin 3) :
    W k 38 * ((∑ j ∈ range 26, prob 38 (fun a r =>
      deepAt j k 38 a r ∧ MiddleBand.allowed (MiddleBand.physical k 38) a r)) +
        spillS (Event.width k) 38) ≤ firstPrice k 38 :=
  (cellDataOf k).first_bound_of_tables (by decide) (by decide) (tables_all k)

theorem middle_retained (k : Fin 3) :
    W k 38 * (∑ j ∈ Ico 26 36, prob 38 (fun a r =>
      deepAt j k 38 a r ∧ MiddleBand.allowed (MiddleBand.physical k 38) a r)) ≤
      midPrice k 38 :=
  (cellDataOf k).middle_bound_of_tables (by decide) (by decide) (tables_all k)

#print axioms front_ok
#print axioms sel_ok
#print axioms trans_ok
#print axioms concrete_and_dispatch_ok
#print axioms first_retained
#print axioms middle_retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load38
