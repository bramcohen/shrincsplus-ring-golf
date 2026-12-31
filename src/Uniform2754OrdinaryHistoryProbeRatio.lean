import Uniform2754OrdinaryHistoryProbeRoll
import Uniform2754OrdinaryHistoryProbeMasks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
namespace Compare
structure Machine (A B S : Type) where
 next : S → A → S
 cost : S → A → ℚ
 endPrice : S → B → ℚ
 cost_pos : ∀ s a,0 ≤ cost s a
 end_pos : ∀ s b,0 ≤ endPrice s b
variable {A B S T : Type}
variable (M : Machine A B S) (L : Machine A B T)
structure Ratio where
 live : ℕ → S → T → Prop
 bound : ℕ → S → T → ℚ
 pos : ∀ n s t,live n s t → 0 ≤ bound n s t
 finish : ∀ s t,live 0 s t → ∀ b,M.endPrice s b ≤ bound 0 s t * L.endPrice t b
 move : ∀ n s t,live (n+1) s t → ∀ a,0 < M.cost s a →
  live n (M.next s a) (L.next t a) ∧
  M.cost s a * bound n (M.next s a) (L.next t a) ≤ bound (n+1) s t * L.cost t a
variable {M L}
end Compare
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
