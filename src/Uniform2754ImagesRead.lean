import Uniform2754ImagesLeaves
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
open Finset BigOperators ShrincsGolfCandidate.Match
noncomputable section
open scoped Classical
set_option maxHeartbeats 2900000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000

variable (D : Finset Query) (seed : BitVec 128)
    (covered : ∀ t : Tips, ∀ j,(rows t).ask j ∈ D)
    (cover : ∀ a,request seed a ∈ D)
    (reads : ∀ k : Used, physicalQuery k.val ∈ D)

def readTapes (t : Tips) (z : Above D) : Tapes :=
  decode (z ∘ lift (rows t) D (covered t))

theorem read_law (t : Tips) : Fair (readTapes D covered t) :=
  (Fair.restrict (V:=BitVec 256) (lift (rows t) D (covered t))).comp (Fair.equiv decode)

def readAll (x : Input D) : Early × Tapes :=
  (early seed D cover reads x,readTapes D covered (leaves D seed x) (above D x))

theorem reset_read (x : Input D) (z : Above D) :
    readAll D seed covered cover reads (reset D x z) =
    (early seed D cover reads x,readTapes D covered (leaves D seed x) z) := by
  have eq : above D (reset D x z) = z :=
    funext fun i => Fair.fill_at (embed D) z x.1 i
  unfold readAll
  rw [early_reset,stable,eq]

theorem readAll_law : Fair (readAll D seed covered cover reads) := by
  intro F
  refine Eq.trans (reset_law D (F ∘ readAll D seed covered cover reads)).symm ?_
  have h := Fair.pair (full_law seed D cover reads)
    (g:=fun x => readTapes D covered (leaves D seed x))
    (fun x => read_law D covered (leaves D seed x))
  refine Eq.trans ?_ (h F)
  apply expect_congr rfl
  intro y _
  exact congrArg F (reset_read D seed covered cover reads y.1 y.2)

#print axioms readAll_law
end
end Alias29.U2754.Images.Bank
