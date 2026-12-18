import Uniform2754OrdinaryHistoryProbeGrid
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

def Hidden.score : S → List A → B → ℚ
  | s,[],b => K.emit s b
  | s,a::w,b => ∑ r,K.edge w.length s a r * Hidden.score r w b

theorem Hidden.pos (s : S) (w : List A) (b : B) : 0 ≤ K.score s w b := by
  induction w generalizing s with
  | nil => exact K.safeEnd s b
  | cons a w ih =>
    rw [Hidden.score]
    exact sum_nonneg (fun r _ => mul_nonneg (K.safe _ _ _ _) (ih _))

structure Mixture where
  basis : ℕ → S → T → ℚ
  positive : ∀ n s t,0 ≤ basis n s t
  last : ∀ s b,K.emit s b ≤ ∑ t,basis 0 s t * H.emit t b
  step : ∀ n s a v,(∑ r,K.edge n s a r * basis n r v) ≤
    ∑ t,basis (n+1) s t * H.edge n t a v

variable {K H}
theorem Mixture.bound (F : Mixture K H) (s : S) (w : List A) (b : B) :
    K.score s w b ≤ ∑ t,F.basis w.length s t * H.score t w b := by
  induction w generalizing s with
  | nil => exact F.last s b
  | cons a w ih =>
    simp only [Hidden.score,List.length_cons]
    refine le_trans (sum_le_sum (s:=univ) (fun r _ =>
      mul_le_mul_of_nonneg_left (ih r) (K.safe w.length s a r))) ?_
    simp_rw [mul_sum,←mul_assoc]
    rw [sum_comm,sum_comm (s:=univ (α:=T)) (t:=univ (α:=T))]
    apply sum_le_sum
    intro v _
    rw [←sum_mul,←sum_mul]
    exact mul_le_mul_of_nonneg_right (F.step _ _ _ _) (H.pos _ _ _)

#print axioms Mixture.bound
end Compare
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
