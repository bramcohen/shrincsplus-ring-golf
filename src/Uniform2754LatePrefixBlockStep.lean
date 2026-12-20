import Uniform2754LatePrefixBlockPrice
import Uniform2754LatePrefixAccrue
import Uniform2754LatePrefixPermute

/-! Maintain the accumulated rank factor from one frame to the next.
The lane witness is needed only when a block closes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset RankMask
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix

def Compiled (q : Tests (Fin n)) (b : Fin 11) (m : Marks) :=
  ∃ (l : List (Fin n)) (μ : Fin n → ℕ), l.Nodup ∧
    m.active ++ m.retired = l.map μ ∧
    (∀ i, q.eligible b i = dates (μ i)) ∧
    (∀ i, i ∉ l → μ i = 0)

theorem rank_step (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j)
    (hj : j < 44) (t : ℕ) (le : t ≤ j) (s : State) (m : Marks) (v : Move)
    (compiled : closing ⟨Event.width k,n,j⟩ t = true → ∀ b : Fin 11, b.val = t/4 →
      Compiled (calendar k x y tr).tests b (updated t s m v)) :
    accrued (calendar k x y tr).tests j (t+1) ≤ accrued (calendar k x y tr).tests j t *
      multiplier rankPrice ⟨Event.width k,n,j⟩ t s m v := by
  let r : Row := ⟨Event.width k,n,j⟩
  let b : Fin 11 := ⟨t/4,by omega⟩
  refine accrued_next _ r le b rfl _ ?_ ?_
  · intro close
    obtain ⟨l,μ,nd,eq,datesEq,rest⟩ := compiled close b rfl
    obtain ⟨f,copy,off⟩ := compact_lanes μ l nd
    unfold multiplier
    dsimp only
    rw [if_pos close,eq]
    refine block_price (k:=k) (x:=x) (y:=y) (tr:=tr) b rfl le close _ f ?_ ?_
    · intro i
      rw [datesEq,copy]
      rfl
    · intro i h
      rw [datesEq,rest i (off i h),dates_zero]
  · intro no
    unfold multiplier
    dsimp only
    rw [if_neg (by simpa only [no] using Bool.false_ne_true : ¬closing r t = true)]

#print axioms rank_step
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
