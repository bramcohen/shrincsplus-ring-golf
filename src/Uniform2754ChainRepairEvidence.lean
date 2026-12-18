import Uniform2754ChainRepairSlots
import Uniform2754ChainRepairMarks
import Uniform2754ChainRepairDirect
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

namespace Coins
variable {q z : ℕ} {i : Fin n} {ys : OrderedOffers n} {b : Bucket n}
    {v : DrawRanks n} {r : Draw n} {U T : Finset (Fin n)} {e : Plan.Key n}

structure block (q z s : ℕ) (v : DrawRanks n) (a : Fin n → Contacts.Path) (w : Contacts.Path)
    (A : Finset (Fin n)) (Y : Wide.Repair.Offer (Fin n)) : Prop where
  selected : Wide.Repair.schedule s q z (missed a w v A s) A Y
  direct : A ⊆ Wide.busy a w s
  marked : ∀ i t,(i,t)∈Y.flatten → t.keeps s (a i) w

theorem verified (l : B=28 ∨ B=32) (fit : viable q z B k x b e.1)
    (h : (s=28 ∧ B=28) ∨ s=32)
    (u : U=used B k x b T e.1)
    (y : e.2.1.1=readBits x B (46-B))
    (t : sameLate (B/4) x.2 v.1)
    (ch : ∀ i∈U, sameLate (B/4) (b i).2 (v.2 i) ∧
      Timing.chosen k B x b e.1 i (e.2.1.2 i))
    (scoreOne : score U e.2.1 r=1)
    {Y : Wide.Repair.Offer (Fin n)}
    (sel : Wide.Repair.fits q z k b x s Y)
    (markers : ∀ i t,(i,t)∈Y.flatten → t.keeps s (wire B r e i) (target B r)) :
    block q z s v (wire B r e) (target B r) (Wide.Repair.direct k b x s) Y := by
  have act (i) (p : i∈Wide.Repair.direct k b x s) : i∈U := by
    rw [u,used]
    rcases h with ⟨rfl,rfl⟩|rfl
    · rw [if_pos rfl]
      exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl p)))
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_union.mpr (Or.inl p)))))
  have p (i) (hi : i∈Wide.Repair.direct k b x s) : sameLate (B/4) (b i).2 (v.2 i) ∧
      ∀ t,s ≤ t → t < s+4 → Reentry.event (wire B r e i) (target B r) t =
        Reentry.event (Event.path k (b i)) (Event.path k x) t := by
    obtain ⟨a,c⟩ := ch i (act i hi)
    have g := seen (ne_zero_of_eq_one scoreOne)
    exact ⟨a,events (r:=r) l fit c h hi (g.2 i (act i hi)) (y ▸ g.1)⟩
  refine ⟨?_,?_,markers⟩
  · rw [gapsEq (by omega) t p]
    exact sel.1
  intro i m
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro quiet
  apply (mem_filter.mp m).2
  exact ⟨trivial,fun j hj => ((p i m).2 _ (Nat.le_add_right _ j) (by omega)).symm.trans (quiet.2 _ hj)⟩
#print axioms verified
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

