import Uniform2754TransportBottomDriverRecognize
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
variable {K A : Type} (w : Layout K) (a : K → Accepted) (u : Setup K A)
 (r : K × Coord → Bool)
def availableInputs : K × Coord → Prop
 | (k,.inl (b,c,d)) => if h : d.val < 7 then r (k,.inl (b,c,⟨d.val+1,by omega⟩)) = true
    else False
 | (k,.inr (b,d)) => if h : d.val+1 < 7 then r (k,.inr (b,⟨d.val+1,h⟩)) = true
    else r (k,.inl (b,false,0)) = true ∧ r (k,.inl (b,true,0)) = true
def Forward := ∀ j, availableInputs r j → r j = true
end
end Uniform2754.Menu.Transport.QueueSite.Layout
