import Uniform2754ChainRepairPhysicalChart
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
variable {I : Type} [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

open Wide.Repair.Hybrid
variable {g q f : ℕ} {M : Policies} {z : Lanes n} {b c : Bin n}

theorem free_bit (d : Run) (X : List Visit) (p : Lane) (t : Bool) :
    let o := view d X
    (if o.advances t p=.a ∧ d=.dark then 1 else 0)+takeBit (o.fresh=true)=
      takeBit (o.advances t p=.a) := by
  by_cases h : d=.dark
  · subst d
    cases X with
    | nil => simp [view,Operation.fresh,takeBit]
    | cons y xs => by_cases e : y.now <;> simp [view,e,Operation.fresh,takeBit]
  dsimp only
  unfold view
  simp only [h,if_false,and_false]
  split_ifs <;> rfl

theorem free_count (ok : b.available g q f s M z) :
    (reserveA z b.Y.run).card + (chart g s b).w.fresh=(census z).a := by
  obtain ⟨u,rfl,h,rfl⟩ := ok
  have e : reserveA (u.source g s) u.run =
      univ.filter (fun i => u.source g s i=.a ∧ u.run i=.dark) := by
    ext i; simp [reserveA,find,participants]
  change (reserveA (u.source g s) u.run).card + (∑ i,takeBit ((u.kinds g s i).fresh=true))=_
  rw [e,card_filter,←sum_add_distrib]
  exact sum_congr rfl fun i _ => free_bit (u.run i) (u.visits g s i) (u.next i) (decide (s=32))
#print axioms free_count
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

