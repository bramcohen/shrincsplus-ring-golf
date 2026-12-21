import Uniform2754ChainLateProofTraceRecent
import Uniform2754ChainLateProofTraceSplit

/-! The set behind the retained count before processing each date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}

def counted (k : Fin 3) (x : Ticket) (y : Bucket n) (a : Schedule n j) (l t : ℕ) :=
  historySet (encode k x y a) l t ∪ retained k x y a t ∪ pending a t

theorem atReset (l : ℕ) : counted k x y a l l = retained k x y a l ∪ pending a l := by
  have h : historySet (encode k x y a) l l = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨d,lo,lt,_⟩ := (mem_filter.mp hi).2
    omega
  rw [counted,h,empty_union]

theorem afterDirect (plan : admissibleStops k x y a r) {l : ℕ} (d : Fin (j+1))
    (lo : l ≤ d.val) :
    historySet (encode k x y a) l (d.val+1) =
      counted k x y a l d.val ∪ fresh k x y a d.val := by
  rw [history_step _ _ _ lo,counted,fresh]
  have sub := pending_subset plan d.val
  ext i
  simp only [encode,mem_union,mem_sdiff]
  have : i ∈ pending a d.val → i ∈ restart k x y a d.val := fun h => sub h
  tauto

theorem counted_step (plan : admissibleStops k x y a r) {l : ℕ} (d : Fin j)
    (lo : l ≤ d.val) :
    counted k x y a l (d.val+1) =
      counted k x y a l d.val ∪ fresh k x y a d.val ∪ pending a (d.val+1) := by
  have sub : retained k x y a (d.val+1) ⊆ historySet (encode k x y a) l (d.val+1) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,d.castSucc,lo,Nat.lt_succ_self _,
      next_iff.mp (mem_filter.mp hi).2.1⟩
  rw [counted,union_eq_left.mpr sub]
  exact congrArg (fun S => S ∪ pending a (d.val+1)) (afterDirect plan d.castSucc lo)

theorem counted_last (plan : admissibleStops k x y a r) {l : ℕ} (lo : l ≤ j) :
    counted k x y a l j = historySet (encode k x y a) l (j+1) := by
  have empty : fresh k x y a j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨d,hd,_⟩ := fresh_direct plan hi
    omega
  exact ((afterDirect plan (Fin.last j) lo).trans (by simp [empty])).symm

#print axioms counted_step
#print axioms counted_last
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
