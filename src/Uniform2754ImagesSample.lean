import Uniform2754ImagesTapes
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000

abbrev Tapes := Hypertree.TopTable × Fixed.Forest
variable (D : Finset Query) (v : Early → Tips)
    (covered : ∀ e j,(rows (v e)).ask j ∈ D)

def sample (e : Early) (h : Above D) : Tapes :=
  decode (h ∘ lift (rows (v e)) D (covered e))

theorem sample_law (e : Early) : Fair (sample D v covered e) :=
  (Fair.restrict (V:=BitVec 256) (lift (rows (v e)) D (covered e))).comp (Fair.equiv decode)

variable (seed : BitVec 128) (cover : ∀ a,request seed a ∈ D)
    (reads : ∀ k : Used, physicalQuery k.val ∈ D)

def observe (x : Input D) := (early seed D cover reads x,
  sample D v covered (early seed D cover reads x) (above D x))

theorem observe_law : Fair (observe D v covered seed cover reads) :=
  adaptive_law seed D cover reads (sample D v covered) (sample_law D v covered)

#print axioms observe_law
end
end Alias29.U2754.Images.Bank
