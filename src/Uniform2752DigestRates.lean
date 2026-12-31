import Uniform2752DigestCensus
import Uniform2752Loop
namespace Uniform2752.Digest
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
open ShrincsGolfCandidate.Match Finset
set_option autoImplicit false
set_option maxHeartbeats 550000
def excludes (f : Place × Stage) (s : Place) : Prop :=
 match f.2 with
 | .second => s.2.2 = f.1.2.2
 | .third => s.2.2.2 = f.1.2.2.2
 | _ => False
def blocked (fs : History Place) (s : Place) := ∃ f ∈ fs, excludes f s
def used (fs : History Place) (s : Place) := ∃ f ∈ fs, s.2 = f.1.2
instance (f : Place × Stage) (s : Place) : Decidable (excludes f s) := by
 unfold excludes
 split <;> infer_instance
instance (fs : History Place) (s : Place) : Decidable (blocked fs s) := by
 unfold blocked
 infer_instance
def select (mark : Mark) (fs : History Place) (a : BitVec 256) : Option Place :=
 match pick mark a with
 | none => none
 | some s => if blocked fs s then none else some s
open scoped Classical
noncomputable section
variable (mark : Mark) (fs : History Place)
end
end Uniform2752.Digest
