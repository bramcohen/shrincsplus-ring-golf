import Uniform2754CarrierWordBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

def keepRun (r : Run) := (r.atSlot 3).live

theorem view_live (r : Run) (xs : List Visit) : (view r xs).finishes = keepRun r := by
  by_cases h : r = .dark
  · subst r
    cases xs with
    | nil => rfl
    | cons v vs => by_cases a : v.now <;> simp [view,a,Operation.finishes] <;> rfl
  simp only [view,if_neg h,keepRun]
  cases (r.atSlot 0).central <;> cases (r.atSlot 3).live <;> rfl

theorem ribbonLive (R : Fin n → Run) (A : Finset (Fin n)) :
    ((ribbon R A).filter keepRun).length = (A.filter fun i => keepRun (R i)).card := by
  unfold ribbon
  rw [List.filter_map,List.length_map]
  have nd := (A.sort_nodup (· ≤ ·)).filter (keepRun ∘ R)
  rw [← List.toFinset_card_of_nodup nd]
  congr 1
  ext i
  simp

theorem survivors {b : Bin n} (h : b.available g q f d M z) :
    (((stripOf g d z b).centers ++ (stripOf g d z b).fresh).filter keepRun).length =
      (stripOf g d z b).w.survivors := by
  let x := chart g d b
  have real : x.real g q f d M z := ⟨b,h,rfl⟩
  have dis : Disjoint (find z .centered) (x.new z) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact Lane.noConfusion ((mem_filter.mp hi).2.symm.trans (mem_filter.mp (mem_inter.mp hj).1).2)
  change ((ribbon x.run (find z .centered) ++ ribbon x.run (x.new z)).filter keepRun).length = _
  rw [List.filter_append,List.length_append,ribbonLive,ribbonLive,
    ←card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _)),
    ←filter_union,←participants_eq real]
  have all : ((participants x.run).filter fun i => keepRun (x.run i)) =
      univ.filter (fun i => keepRun (x.run i)) := by
    ext i
    simp only [participants,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
    intro hi eq
    rw [eq] at hi
    contradiction
  rw [all,card_filter]
  change _ = ∑ i, takeBit ((b.Y.ops g d i).finishes = true)
  simp only [Body.ops,Leg.kinds,view_live]
  rfl

#print axioms survivors

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
