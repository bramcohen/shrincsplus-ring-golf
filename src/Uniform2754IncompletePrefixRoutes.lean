import Uniform2754IncompletePrefixOutline
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Layout
variable {g stop l r : ℤ} {xs : List Spot}

def routes (D : Cover.Band Spot) (tiles : Finset Spot) (g stop : ℤ) :
    ℕ → ℤ → ℤ → Finset (List Spot)
  | 0,_,r => if r = stop then {[]} else ∅
  | n+1,l,r => (if r = stop then {[]} else ∅) ∪
      (tiles.filter fun z => D.reaches g r z ∧ l < D.left z).biUnion fun z =>
        (routes D tiles g stop n (r+g) (D.right z)).image (List.cons z)

theorem routeMem (D : Cover.Band Spot) (tiles : Finset Spot) (tr : D.Trail g stop l r xs)
    (mem : ∀ z ∈ xs, z ∈ tiles) (n : ℕ) (len : xs.length ≤ n) :
    xs ∈ routes D tiles g stop n l r := by
  induction tr generalizing n with
  | done => cases n <;> simp [routes]
  | @take l r z zs reach prev trail ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      rw [routes]
      refine mem_union_right _ (mem_biUnion.mpr ⟨z,
        mem_filter.mpr ⟨mem z (by simp),reach,prev⟩,?_⟩)
      exact mem_image_of_mem _ (ih (fun a ha => mem a (List.mem_cons_of_mem _ ha))
        n (by simpa using len))

#print axioms routeMem
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
