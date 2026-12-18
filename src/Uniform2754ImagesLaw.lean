import Uniform2754ImagesAddress
import Uniform2754CallsProducts
namespace Alias29.U2754.Images
open Alias29.Images.FieldTree Uniform2754.Calls ShrincsGolf
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 35000

abbrev RawTable := (p : Packet) → Fin (raw p.1.val p.2.2.val)
def gather (a : Address → BitVec 256) (p : Packet) : Fin (raw p.1.val p.2.2.val) :=
  packed (grpCalls p.1.val p.2.2.val) (fun c => a ⟨p,c⟩)

theorem gather_bij : Function.Bijective gather := by
  constructor
  · intro a b h
    funext x
    rcases x with ⟨p,c⟩
    exact congrFun ((packed_bij _).1 (show packed _ (fun i => a ⟨p,i⟩) =
      packed _ (fun i => b ⟨p,i⟩) from congrFun h p)) c
  intro y
  let e (p : Packet) : (Fin (grpCalls p.1.val p.2.2.val) → BitVec 256) ≃ Fin (raw p.1.val p.2.2.val) :=
    Equiv.ofBijective _ (packed_bij (grpCalls p.1.val p.2.2.val))
  exact ⟨fun x => (e x.1).symm (y x.1) x.2,funext fun p => (e p).apply_symm_apply (y p)⟩

variable (seed : BitVec 128) (D : Finset Query)
    (cover : ∀ a,request seed a ∈ D)
include cover in
def select : Address ↪ ↥D :=
  ⟨fun a => ⟨request seed a,cover a⟩,fun _ _ eq => distinct seed (congrArg Subtype.val eq)⟩

theorem packet_law :
    Fair (fun h : ↥D → BitVec 256 => gather (h ∘ select seed D cover)) :=
  (Fair.restrict (V:=BitVec 256) (select seed D cover)).comp
    (Fair.equiv (Equiv.ofBijective gather gather_bij))
#print axioms packet_law
end
end Alias29.U2754.Images
