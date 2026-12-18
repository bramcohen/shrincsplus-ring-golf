import Uniform2754ImagesStreamRoot
import Uniform2754ImagesLocalPrice
namespace Uniform2754.Calls.Wire.Opening
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

theorem replayBill (w : Width) (p : Place) (x : Table → Bases) (r : Table → Request) (a : Table) :
    ∃ n, RootReplay w p (x a) (r a) (relevant w p a)
      (chargeAt w p x r a).work (n,failAt w p x r a) ∧
      n = (physicalOutcome w p (x a) (r a) (relevant w p a)).1 := by
  refine ⟨_,?_,rfl⟩
  rw [chargeAt,meterExact]
  exact replayRoot w p (x a) (r a) (relevant w p a)
#print axioms replayBill
end
end Uniform2754.Calls.Wire.Opening
