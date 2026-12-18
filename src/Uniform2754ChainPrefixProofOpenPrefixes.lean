import Uniform2754ChainPrefixProofOpenForward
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


namespace SheetMass






open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}





open Forest Forest.Walk

namespace Arrival
variable {D : Band Tile} {g l r stop t : ℤ} {xs : List Tile}



variable {p : Tile → ℚ} {U : Finset Tile} {F : ℤ → ℤ → ℚ} {N : ℤ}

theorem prefixes (w : Forward D U g N p F) (d : ℕ) :
    ∀ r t : ℤ, 0 ≤ r → r ≤ N → r.toNat ≤ d →
    ∃ X : Finset (List Tile), (∀ xs, bounded D g r t xs → xs ∈ X) ∧
      (∑ xs ∈ X, Walk.charge p xs) ≤ F r t := by
  have base (t : ℤ) : ∃ X : Finset (List Tile), (∀ xs, bounded D g 0 t xs → xs ∈ X) ∧
      (∑ xs ∈ X, Walk.charge p xs) ≤ F 0 t :=
    ⟨{[]},fun _ h => mem_singleton.mpr (initial h), by simpa [Walk.charge] using w.start t⟩
  induction d with
  | zero =>
    intro r t lo hi d
    rw [show r=0 by omega]
    exact base t
  | succ d ih =>
    intro r t lo hi dr
    by_cases h : r=0
    · subst r;exact base t
    choose! G sub le using ih
    let S := incoming D U g r t
    refine ⟨S.biUnion (appendMenu D G),?_,?_⟩
    · intro xs hx
      obtain ⟨e,m,ys,v,rfl⟩ := previous hx (by omega) w.contains
      have k := mem_Ico.mp (mem_product.mp (mem_filter.mp m).1).2
      exact mem_biUnion.mpr ⟨e,m,mem_image.mpr
        ⟨ys,sub e.2 _ k.1 (by omega) (by omega) _ v,rfl⟩⟩
    refine (sumUnionBound S _ _ (walkPos w.nn)).trans ?_
    refine le_trans (sum_le_sum ?_) (w.step r t (by omega) hi)
    intro e m
    have k := mem_Ico.mp (mem_product.mp (mem_filter.mp m).1).2
    exact appendCost w.nn G e (le e.2 _ k.1 (by omega) (by omega))
#print axioms prefixes
end Arrival
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
