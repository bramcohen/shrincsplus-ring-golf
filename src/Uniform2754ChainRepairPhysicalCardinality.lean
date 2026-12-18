import Uniform2754ChainRepairPhysicalRecover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account.Colors
open Rolling
variable {I : Type} [Fintype I] [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

theorem countDepart (o : I → Operation) :
    (exits o).card=(summarize o p 0 0).departures := by
  have eq : (exits o).card + ∑ i,takeBit ((o i).finishes=true) =
      (∑ i,takeBit ((o i).starts=true))+(∑ i,takeBit ((o i).fresh=true)) := by
    rw [exits,card_filter,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases o i <;> decide +kernel
  dsimp only [Rolling.Block.departures,Rolling.Block.opened,summarize];omega

theorem countMark (o : I → Operation) : (markers o p).card=(summarize o p 0 0).returns :=
  markerCard o p

theorem countB (x : usable o a last p) :
    (idleSlots o a .b).card=(census p).a+(if last then (census p).b-taken o p .b else 0) := by
  have num : (waiting o p .b).card+taken o p .b=(census p).b := by
    rw [splitCard,findCard];rfl
  rw [←num,Nat.add_sub_cancel]
  rw [←x.2,idleSlots,card_filter,waiting,card_filter]
  unfold census
  cases last
  · simp only [Bool.false_eq_true,if_false,add_zero]
    apply sum_congr rfl
    intro i _
    have h := x.1 i
    unfold shift
    cases e : o i <;> cases j : p i <;> rw [e,j] at h <;> first | decide +kernel | exact False.elim (by exact absurd h (by decide))
  simp only [if_true,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h := x.1 i
  unfold shift
  cases e : o i <;> cases j : p i <;> rw [e,j] at h <;> first | decide +kernel | exact False.elim (by exact absurd h (by decide))

theorem countD (x : usable o a last p) :
    (idleSlots o a .d).card=((census p).c-taken o p .c)+((census p).d-taken o p .d) := by
  have c : (waiting o p .c).card+taken o p .c=(census p).c := by
    rw [splitCard,findCard];rfl
  have d : (waiting o p .d).card+taken o p .d=(census p).d := by
    rw [splitCard,findCard];rfl
  rw [←c,←d,Nat.add_sub_cancel,Nat.add_sub_cancel,←x.2,idleSlots,waiting,waiting,card_filter,
    card_filter,card_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold shift
  cases last <;> cases o i <;> cases p i <;> decide +kernel
#print axioms countB
#print axioms countD
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

