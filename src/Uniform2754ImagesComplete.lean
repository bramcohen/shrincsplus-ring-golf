import Uniform2754ImagesJoint
import Uniform2754CallsPackets
namespace Alias29.U2754.Images
open Finset BigOperators ShrincsGolfCandidate.Match
open Uniform2754.Calls ShrincsGolf
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 600

theorem searched {w p k} (h : Wire.searchAt w p (Wire.physical k)) : occupied k := by
  rcases h with h | h
  · obtain ⟨_,_,a,_⟩ := Wire.kids_parent h
    cases a with
    | base b => exact Or.inl ⟨_,_,b.resolve_right (fun e => e)⟩
    | join b => exact Or.inr ⟨_,_,b⟩
  · exact Or.inr ⟨_,_,h⟩

def forget : Used ↪ Wire.Packet := ⟨Subtype.val,Subtype.val_injective⟩
variable (seed : BitVec 128) (D : Finset Query) (cover : ∀ a,request seed a ∈ D)
    (reads : ∀ k : Used, physicalQuery k.val ∈ D)
abbrev Input (D : Finset Query) := (↥D → BitVec 256) × Wire.Table

def complete (x : Input D) : Wire.Table :=
  Fair.fill forget (x.1 ∘ useAt D reads) x.2

theorem agree (x : Input D) {w p k} (h : Wire.searchAt w p (Wire.physical k)) :
    complete D reads x k = x.1 ⟨physicalQuery k,reads ⟨k,searched h⟩⟩ :=
  Fair.fill_at forget _ x.2 ⟨k,searched h⟩

theorem full_law :
    Fair (fun x : Input D => (gather (x.1 ∘ select seed D cover),complete D reads x)) := by
  intro F
  have j := joint_law seed D cover reads
  rw [ShrincsGolfCandidate.Match.ex_prod]
  refine Eq.trans (j (fun y => 𝔼 z, F (y.1,Fair.fill forget y.2 z))) ?_
  rw [ShrincsGolfCandidate.Match.ex_prod,ShrincsGolfCandidate.Match.ex_prod]
  apply Finset.expect_congr rfl
  intro r _
  have h := Fair.extend (V:=BitVec 256) forget (fun t => F (r,t))
  rw [ShrincsGolfCandidate.Match.ex_prod] at h
  exact h

#print axioms agree
#print axioms full_law
end
end Alias29.U2754.Images
