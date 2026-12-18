import Uniform2754ImagesPlace
import Uniform2754ImagesAddress
namespace Alias29.U2754.Images
open Alias29.Images.FieldTree Alias29.Images.Tree
open Alias29.U2754.Digest (Place)
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

def treeAt (s : Place) : Fin 4 → ℕ := ![pos1 s,pos2 s,s.2.2.2.val,0]
def leafAt (s : Place) : Fin 4 → ℕ := ![s.1.val,s.2.1.val,s.2.2.1.val,s.2.2.2.val]
def parentAt (s : Place) : Fin 4 → ℕ := ![(owner s).val,pos1 s,pos2 s,s.2.2.2.val]
def stride : Fin 4 → ℕ := ![512,1024,512,512]

theorem digits (s : Place) (i : Fin 4) :
    parentAt s i / stride i = treeAt s i ∧ parentAt s i % stride i = leafAt s i := by
  fin_cases i
  · exact (split0 s).symm
  · exact (split1 s).symm
  · exact (split2 s).symm
  · change s.2.2.2.val / 512 = 0 ∧ s.2.2.2.val % 512 = s.2.2.2.val
    have := s.2.2.2.isLt
    omega

theorem valid (s : Place) (i : Fin 4) :
    treeAt s i < trees i ∧ leafAt s i < htN i.val := by
  have a : s.1.val < 512 := s.1.isLt
  have b := s.2.1.isLt
  have c : s.2.2.1.val < 512 := s.2.2.1.isLt
  have d := s.2.2.2.isLt
  fin_cases i
  · change pos1 s < 1024*512*412 ∧ s.1.val < 512
    unfold pos1 pos2
    omega
  · change pos2 s < 512*412 ∧ s.2.1.val < 992
    unfold pos2
    omega
  · exact ⟨d,c⟩
  · exact ⟨Nat.zero_lt_one,d⟩

def packetAt (s : Place) (i : Fin 4) : Packet :=
  ⟨i,⟨_,(valid s i).1⟩,⟨leafAt s i / 12,by
    have := (valid s i).2
    unfold nGrps
    omega⟩⟩

theorem slot (s : Place) (i : Fin 4) :
    leafAt s i % 12 < grpLeaves i.val (packetAt s i).2.2.val ∧
    12*(packetAt s i).2.2.val + leafAt s i % 12 = leafAt s i := by
  have := (valid s i).2
  change leafAt s i % 12 < min 12 (htN i.val - 12*(leafAt s i / 12)) ∧
    12*(leafAt s i / 12) + leafAt s i % 12 = leafAt s i
  omega

#print axioms digits
#print axioms slot
end Alias29.U2754.Images
