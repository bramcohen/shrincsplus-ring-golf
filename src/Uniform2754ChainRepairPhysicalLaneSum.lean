import Uniform2754ChainRepairPhysicalLane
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

theorem laneSum {V : Finset Anonymous} {t : Strip} {p : Census}
    (live : ∀ y∈V,y.live g q f s M z)
    (same : ∀ y∈V,y.strip=t ∧ y.P=p)
    (nonempty : V.Nonempty) :
    (∑ y∈V,y.cost s) ≤ Rolling.lane (decide (s=32)) t.block p (census z) := by
  have valid : t.w.valid := by
    obtain ⟨y,hy⟩ := nonempty
    rw [←(same y hy).1]
    exact (part_eq (live y hy)).1
  have inj : Set.InjOn index V := by
    intro a ha b hb e
    have t1 := (same a ha).1.trans (same b hb).1.symm
    have t2 := (same a ha).2.trans (same b hb).2.symm
    cases a
    cases b
    simp only [index,Prod.mk.injEq] at e
    rw [Anonymous.mk.injEq]
    exact ⟨t1,t2,e⟩
  have sub : V.image index ⊆ ranges p := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    rw [←(same y hy).2]
    exact (part_eq (live y hy)).2.1
  calc
    _ = ∑ i∈V.image index,part s t p (census z) i := by
      rw [sum_image inj]
      exact sum_congr rfl fun y hy => by
        rw [←(same y hy).1,←(same y hy).2];exact (part_eq (live y hy)).2.2
    _ ≤ ∑ i∈ranges p,part s t p (census z) i :=
      sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => part_nn valid _ _ _ i)
    _ = _ := by simp only [Rolling.expand,ranges,sum_product,part]
#print axioms laneSum
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

