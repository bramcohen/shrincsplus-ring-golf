import Uniform2754TransportBottomDriverRetained
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
variable {K A : Type} (w : Layout K) (a : K → Accepted) (u : Setup K A)
def place {I : Type} : Read I → Read Unit
 | .quarter p i _ => .quarter p i 0
 | .unary p j i d _ => .unary p j i d ()
 | .half p i _ _ => .half p i () ()
 | .owner p i _ _ => .owner p i () ()
def pin : Output K → Output K
 | .nonce k b c _ => .nonce k b c ((a k).q b c).selected
 | .q k b c d _ => .q k b c d ((a k).q b c).selected
 | .pair k b _ => .pair k b ((a k).h b).selected
 | .h k b d _ => .h k b d ((a k).h b).selected
def addresses (n : ℕ) (o : Output K) : Prop :=
 ∃ b v, ∃ r : Read Half, n = packet b v r ∧ place r = place (w.read o)
def target (n : ℕ) : Option Label :=
 if h : ∃ o, w.addresses n o then some (saved a (pin a h.choose)) else none
end
end Uniform2754.Menu.Transport.QueueSite.Layout
