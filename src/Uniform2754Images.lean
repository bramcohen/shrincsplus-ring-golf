import Uniform2754ImagesProduct
import Uniform2754ImagesPack
import Uniform2754ImagesLayout
namespace Alias29.U2754.Images
open Alias29.Images.FieldTree Finset Short2755.Windows
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def packetGroup (i : Packet) : Group := ⟨i.1.val,i.2.2.val,i.2.2.isLt⟩

def packetWeight (j : Group) (a : List ℕ) : ℚ :=
  ((univ.filter fun x : Fin (grpCalls j.l j.g) → BitVec 256 =>
    coefsOf (grpCoefs j.l j.g) (joinAns (List.ofFn x)) = a).card:ℚ) *
      modulus j.l j.g / raw j.l j.g

theorem packetWeight_eq (j : Group) (a : List ℕ) : packetWeight j a = density j a := by
  let e : (Fin (grpCalls j.l j.g) → BitVec 256) ≃ Fin (raw j.l j.g) := Equiv.ofBijective _ (packed_bij (grpCalls j.l j.g))
  have h : (univ.filter fun x : Fin (grpCalls j.l j.g) → BitVec 256 =>
      coefsOf (grpCoefs j.l j.g) (joinAns (List.ofFn x)) = a).card =
      (fiber j.l j.g a).card := by
    apply card_equiv e
    intro x
    simp only [fiber,mem_filter,mem_univ,true_and]
    rfl
  unfold packetWeight density
  rw [h]

theorem layoutBound {X : Type} (s : Finset X) (a : X → Packet → List ℕ)
    (pay : X → ℚ) (p : ∀ x ∈ s,0 ≤ pay x) :
    (∑ x ∈ s,(∏ i, packetWeight (packetGroup i) (a x i)) * pay x) ≤
      biasFactor * ∑ x ∈ s,pay x := by
  simp_rw [packetWeight_eq]
  exact pay_le packetGroup count s a pay p
#print axioms layoutBound
end
end Alias29.U2754.Images
