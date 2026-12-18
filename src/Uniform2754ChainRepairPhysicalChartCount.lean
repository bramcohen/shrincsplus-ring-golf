import Uniform2754ChainRepairPhysicalChartLaw
import Uniform2754ChainRepairPhysicalFresh
import Uniform2754ChainRepairPhysicalLate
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
variable {x : Chart n} {U : Finset (Bin n)}

theorem chartCount (h : ∀ b∈U,b.available g q f s M z)
    (e : ∀ b∈U,chart g s b=x) (has : U.Nonempty) :
    U.card * perm x.sizes * residual (decide (s=32)) x.P x.j x.r x.k *
      (census z).a.choose x.w.fresh * x.w.fresh.factorial ≤ scale (census z) := by
  let A := reserveA z x.run
  let B := find z .b
  have small : U.card≤(labelings A B x.sizes).card := by
    refine card_le_card_of_injOn (fun b => names (b.sheet g s)) ?_ ?_
    · intro b hb
      dsimp only [A,B]
      rw [←e b hb]
      exact named (h _ hb)
    intro b hb c hc t
    exact chart_unique (h b hb) (h c hc) ((e b hb).trans (e c hc).symm) t
  obtain ⟨b,hb⟩ := has
  have free : A.card + x.w.fresh=(census z).a := by
    unfold A
    rw [←e b hb]
    exact free_count (h _ hb)
  have late : draws false x.sizes + x.w.early=x.w.marks := by
    rw [←e b hb]; exact lateCount (h _ hb)
  have stat := chartLaw (h b hb)
  rw [e b hb] at stat
  obtain ⟨_,_,shifted,r,k⟩ := stat
  have be : B.card=(census z).b := findCard z .b
  have idle : (B.card - draws false x.sizes).factorial * (census z).c.factorial *
      (census z).d.factorial = residual (decide (s=32)) x.P x.j x.r x.k := by
    rw [be,←shifted,residual]
    dsimp only [Rolling.changed]
    congr 2
    · congr 1
      omega
    · congr 1
      omega
  have count : U.card * perm x.sizes * (B.card - draws false x.sizes).factorial ≤
      A.card.factorial * B.card.factorial := by
    refine le_trans ?_ (counting A B x.sizes)
    rw [mul_assoc]
    exact Nat.mul_le_mul small (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)))
  have eq : A.card.factorial * (census z).a.choose x.w.fresh * x.w.fresh.factorial =
      (census z).a.factorial := by
    rw [←free,add_comm]
    exact (by rw [←squash]; ring)
  rw [←idle,scale,←eq,←be]
  have goal := Nat.mul_le_mul_right ((census z).c.factorial * (census z).d.factorial *
      (census z).a.choose x.w.fresh * x.w.fresh.factorial) count
  refine le_trans ?_ (goal.trans ?_) <;> exact le_of_eq (by ring)
#print axioms chartCount
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

