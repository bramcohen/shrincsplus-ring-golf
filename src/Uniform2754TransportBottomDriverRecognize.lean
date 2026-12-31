import Uniform2754TransportBottomDriverPublic
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
variable {K S : Type} (w : Layout K) (a : K → Accepted) (u : Setup K S)
 (released : K × Coord → Bool) (x : K × Coord → Label)
def restored (v : K × Coord → Option Label) : K × Coord → Label :=
 fun j => (v j).getD (0,0)
def middle : Output K → Prop
 | .nonce .. => False
 | _ => True
def Recognized (v : K × Coord → Option Label) (n : ℕ) (o : Output K) : Prop :=
 examined a o ∧ middle o ∧ w.firstMissing a u released (w.read o) = none ∧
 (w.build a u).keys (restored v) (w.read o) = n
variable [Fintype K] [DecidableEq K]
end
end Uniform2754.Menu.Transport.QueueSite.Layout
