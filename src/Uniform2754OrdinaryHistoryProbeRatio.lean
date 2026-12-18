import Uniform2754OrdinaryHistoryProbeTreePrice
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

def Machine.price : S → List A → B → ℚ
  | s,[],b => M.endPrice s b
  | s,a::w,b => M.cost s a * Machine.price (M.next s a) w b

theorem Machine.positive (s : S) (w : List A) (b : B) : 0 ≤ M.price s w b := by
  induction w generalizing s with
  | nil => exact M.end_pos s b
  | cons a w ih => exact mul_nonneg (M.cost_pos _ _) (ih _)

structure Ratio where
  live : ℕ → S → T → Prop
  bound : ℕ → S → T → ℚ
  pos : ∀ n s t,live n s t → 0 ≤ bound n s t
  finish : ∀ s t,live 0 s t → ∀ b,M.endPrice s b ≤ bound 0 s t * L.endPrice t b
  move : ∀ n s t,live (n+1) s t → ∀ a,0 < M.cost s a →
    live n (M.next s a) (L.next t a) ∧
    M.cost s a * bound n (M.next s a) (L.next t a) ≤ bound (n+1) s t * L.cost t a

variable {M L}
theorem Ratio.sound (R : Ratio M L) (w : List A) (b : B) (s : S) (t : T)
    (live : R.live w.length s t) :
    M.price s w b ≤ R.bound w.length s t * L.price t w b := by
  induction w generalizing s t with
  | nil => exact R.finish s t live b
  | cons a w ih =>
    by_cases h : 0 < M.cost s a
    · obtain ⟨e,f⟩ := R.move w.length s t live a h
      rw [Machine.price,Machine.price,List.length_cons]
      refine le_trans (mul_le_mul_of_nonneg_left (ih _ _ e) h.le) ?_
      rw [←mul_assoc,←mul_assoc]
      exact mul_le_mul_of_nonneg_right f (L.positive _ _ _)
    have e := (M.cost_pos s a).antisymm (not_lt.mp h)
    rw [Machine.price,←e,zero_mul]
    exact mul_nonneg (R.pos _ _ _ live) (L.positive _ _ _)

#print axioms Ratio.sound
end Compare
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
