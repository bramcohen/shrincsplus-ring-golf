import Uniform2754ImagesPhysical
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
open Finset BigOperators ShrincsGolfCandidate.Match
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000
set_option synthInstance.maxSize 35000

variable (D : Finset Query) (reads : ∀ k : Used, physicalQuery k.val ∈ D)
abbrev Column := Used → BitVec 256
def renew (x : Input D) (y : Column × Wire.Table) : Input D :=
  (Fair.fill (useAt D reads) y.1 x.1,y.2)

theorem renew_law : Fair (fun y : Input D × (Column × Wire.Table) => renew D reads y.1 y.2) := by
  let e : Input D × (Column × Wire.Table) ≃
      (Column × (↥D → BitVec 256)) × (Wire.Table × Wire.Table) :=
    ⟨fun x => ((x.2.1,x.1.1),(x.2.2,x.1.2)),fun y => ((y.1.2,y.2.2),(y.1.1,y.2.1)),
      fun _ => rfl,fun _ => rfl⟩
  have first : Fair (@Prod.fst Wire.Table Wire.Table) := by
    intro F
    rw [ex_prod]
    simp
  exact (Fair.equiv e).comp ((Fair.extend (V:=BitVec 256) (useAt D reads)).prod first)

theorem renew_complete (x : Input D) (y : Column × Wire.Table) :
    complete D reads (renew D reads x y) = Fair.fill forget y.1 y.2 := by
  have a : (renew D reads x y).1 ∘ useAt D reads = y.1 :=
    funext fun i => Fair.fill_at _ _ _ i
  unfold complete
  rw [a]
  rfl

theorem renew_off (x : Input D) (y : Column × Wire.Table) (i : ↥D)
    (h : ∀ k : Used,physicalQuery k.val ≠ i.val) : (renew D reads x y).1 i = x.1 i := by
  have no : ¬ ∃ k,useAt D reads k = i := by
    rintro ⟨k,e⟩
    exact h k (congrArg Subtype.val e)
  simp [renew,Fair.fill,Fair.pick,no]
#print axioms renew_law
#print axioms renew_complete
end
end Alias29.U2754.Images.Bank
