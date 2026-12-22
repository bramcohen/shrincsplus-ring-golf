import Uniform2754OrderedGapEnvelopeLimit
import Uniform2754OrderedGapIndexEq
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Capacity
open Contacts Paths Batch Finset Prefix.Mixed Prefix.Mixed.Ending _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000


theorem within (u : ℕ) (b : Fin 11) (k m : ℕ) (i : Bool) (lim : k+m ≤ 25) :
    Forward.Within u b.val k i m := by
  intro p hp t ht
  constructor
  · intro c hc
    unfold _root_.Alias29.PairLite.Book.endAt
    apply price_le
    intro j hj
    have h := end_le u b c k j (p-j+t) i hc (by omega)
    rwa [show j+(p-j+t) = p+t by omega,show k+j+(p-j+t) = k+p+t by omega] at h
  intro o hit s _
  unfold _root_.Alias29.PairLite.Book.whole
  apply price_le
  intro j hj
  have h := full_le u b.val k j (p-j+t) i o hit s (by omega)
  rwa [show j+(p-j+t) = p+t by omega,show k+j+(p-j+t) = k+p+t by omega] at h

#print axioms within
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Capacity
