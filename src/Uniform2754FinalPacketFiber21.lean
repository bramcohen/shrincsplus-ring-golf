import Uniform2754Images
import Uniform2754ImagesLaw
namespace Alias29.U2754.Images
open Alias29.Images.FieldTree Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

def unpackCoefficients (r : RawTable) (i : Packet) :=
  coefsOf (grpCoefs i.1.val i.2.2.val) (r i).val

def fieldCount : ℕ := ∏ i : Packet, modulus i.1.val i.2.2.val

theorem countLayouts (a : Packet → List ℕ) :
    (univ.filter fun r : RawTable => unpackCoefficients r = a).card =
    ∏ i : Packet, (fiber i.1.val i.2.2.val (a i)).card := by
  have eq : (univ.filter fun r : RawTable => unpackCoefficients r = a) =
      Fintype.piFinset (fun i : Packet => fiber i.1.val i.2.2.val (a i)) := by
    ext r
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,fiber]
    exact funext_iff
  rw [eq,Fintype.card_piFinset]

theorem layoutDensity (a : Packet → List ℕ) :
    ((univ.filter fun r : RawTable => unpackCoefficients r = a).card:ℚ) * fieldCount /
      Fintype.card RawTable = ∏ i, packetWeight (packetGroup i) (a i) := by
  rw [countLayouts]
  simp only [RawTable,Fintype.card_pi,Fintype.card_fin,packetWeight_eq,density,
    packetGroup,fieldCount,Nat.cast_prod,prod_div_distrib,prod_mul_distrib]
#print axioms layoutDensity
end
end Alias29.U2754.Images
