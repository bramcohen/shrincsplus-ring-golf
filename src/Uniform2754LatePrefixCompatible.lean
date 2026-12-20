import Uniform2754LatePrefixTail
import Uniform2754LatePrefixWindows
import Uniform2754LatePrefixOffset

/-! Translate the count and signal invariant into the compatibility
test of the integer fold, using the exact final release data. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

def finalCount (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (z : ℕ) :=
  (book z (active k x y tr (j+1)) (observed k x y tr (j+1))).card

theorem final_active (h : i ∈ active k x y tr (j+1)) :
    observed k x y tr (j+1) i = j+1 := by
  apply le_antisymm (lastObs_bound _ _ _).1
  exact (lastObs_bound _ _ _).2.2 _ le_rfl (mem_active.mp h).1

theorem final_count (c : Core k x y tr (j+1) s μ p) :
    finalCount k x y tr (rowFor k n j).start = s.count := by
  have eq : entryPhase (rowFor k n j) (j+1) = (rowFor k n j).start := by
    unfold entryPhase rowFor Row.start Row.block
    dsimp only
    split_ifs <;> omega
  have count := c.counts.count
  rw [eq,busy,waiting_done,union_empty] at count
  exact count.symm

theorem final_now (c : Core k x y tr (j+1) s μ p) (flags : Recorded k x y tr (j+1) s) :
    present (0 < finalCount k x y tr (rowFor k n j).block) =
      (s.flags.testBit 3 || s.center != 0).toNat := by
  have eq : 0 < finalCount k x y tr (rowFor k n j).block ↔
      (s.flags.testBit 3 || s.center != 0) = true := by
    simp only [finalCount,card_pos,book,union_nonempty,filter_nonempty_iff,mem_univ,
      true_and,Bool.or_eq_true,bne_iff_ne,c.center,flags.last]
    rw [←card_pos,Nat.pos_iff_ne_zero,or_comm]
  unfold present
  rw [eq]
  cases s.flags.testBit 3 <;> cases (s.center != 0) <;> simp

theorem final_compatible (legal : Legal k x y tr) (lo : 12 ≤ j)
    (c : Core k x y tr (j+1) s μ p) (flags : Recorded k x y tr (j+1) s) :
    let r := rowFor k n j
    let count := finalCount k x y tr r.start
    let now := present (0 < finalCount k x y tr r.block)
    let bit := windowBit r (finalExtra k x y tr)
    let a := min n count
    let b := min a (now + bit 2 + bit 1)
    let m := min (a-b) (if j%4 = 0 then bit 0 else 0)
    compatible r s a b m = true := by
  have bound : finalCount k x y tr (rowFor k n j).start ≤ n := by
    unfold finalCount
    simpa using card_le_univ (book (rowFor k n j).start (active k x y tr (j+1))
      (observed k x y tr (j+1)))
  exact Signals.pack (r:=rowFor k n j) flags lo (fun _ => final_sub)
    (fun _ => final_late legal) n _ _ (final_count c) bound (final_now c flags)

#print axioms final_compatible
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
