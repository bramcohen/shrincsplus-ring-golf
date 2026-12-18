import Uniform2754CallsRenew
import Uniform2754ImagesLayout
namespace Alias29.U2754.Images
open Uniform2754.Calls
open Alias29.U2754.Digest (Place)
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

def pos2 (s : Place) := s.2.2.1.val + 512*s.2.2.2.val
def pos1 (s : Place) := s.2.1.val + 1024*pos2 s
def pos0 (s : Place) := s.1.val + 512*pos1 s

theorem bound0 (s : Place) : pos0 s < 2^40 := by
  have a : s.1.val < 512 := s.1.isLt
  have b := s.2.1.isLt
  have c : s.2.2.1.val < 512 := s.2.2.1.isLt
  have d := s.2.2.2.isLt
  unfold pos0 pos1 pos2
  omega

theorem split0 (s : Place) : pos0 s % 512 = s.1.val ∧ pos0 s / 512 = pos1 s := by
  have a : s.1.val < 512 := s.1.isLt
  unfold pos0
  omega

theorem split1 (s : Place) : pos1 s % 1024 = s.2.1.val ∧ pos1 s / 1024 = pos2 s := by
  have b := s.2.1.isLt
  unfold pos1
  omega

theorem split2 (s : Place) : pos2 s % 512 = s.2.2.1.val ∧ pos2 s / 512 = s.2.2.2.val := by
  have c : s.2.2.1.val < 512 := s.2.2.1.isLt
  unfold pos2
  omega

def owner : Fixed.Layout where
  toFun s := ⟨pos0 s,bound0 s⟩
  inj' := by
    intro s t e
    have h : pos0 s = pos0 t := congrArg Fin.val e
    have a := split0 s
    have b := split0 t
    have c := split1 s
    have d := split1 t
    have i := split2 s
    have j := split2 t
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega))
      (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

theorem owner_suffix (s t : Place) : (owner s).val / 512 = (owner t).val / 512 ↔ s.2 = t.2 := by
  change pos0 s / 512 = pos0 t / 512 ↔ _
  rw [(split0 s).2,(split0 t).2]
  constructor
  · intro h
    have c := split1 s
    have d := split1 t
    have i := split2 s
    have j := split2 t
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  intro e
  unfold pos1 pos2
  rw [e]
#print axioms owner_suffix
end Alias29.U2754.Images
