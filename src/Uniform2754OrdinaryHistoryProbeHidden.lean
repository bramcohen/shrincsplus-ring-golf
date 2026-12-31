import Uniform2754OrdinaryHistoryProbeEnvelope
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
namespace Compare
structure Hidden (A B S : Type) where
 edge : ℕ → S → A → S → ℚ
 emit : S → B → ℚ
 safe : ∀ n s a t,0 ≤ edge n s a t
 safeEnd : ∀ s b,0 ≤ emit s b
variable {A B S T : Type} [Fintype S] [Fintype T]
variable (K : Hidden A B S) (H : Hidden A B T)
structure Mixture where
 basis : ℕ → S → T → ℚ
 positive : ∀ n s t,0 ≤ basis n s t
 last : ∀ s b,K.emit s b ≤ ∑ t,basis 0 s t * H.emit t b
 step : ∀ n s a v,(∑ r,K.edge n s a r * basis n r v) ≤
  ∑ t,basis (n+1) s t * H.edge n t a v
variable {K H}
end Compare
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
