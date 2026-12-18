import Uniform2754ChainLateProofSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset Contacts Batch Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def feasible (h n : ℕ) (m : Fin 9) : Prop :=
  m.val+3 ≤ n ∨ (m.val=8 ∧ h=11 ∧ 12 ≤ n+2)

theorem necessaryClass (k : Fin 3) (n j h : ℕ) (hh : h ≤ 11)
    (m : Fin 9) (b : Bucket n) (x : Ticket)
    (e : completeClass j h hh m k n b x) : feasible h n m := by
  let xs := selected k n j h hh x b
  have c : Cover.Complete (firstFrame k x j) (Event.tapes k b) (j+1) h xs := by
    unfold xs
    rw [selected,dif_pos e.1]
    exact (physicalShapes k n j h x b e.1 hh).choose_spec.1
  have large : xs.length ≤ n+2 := atMostLoad c hh
  have sizes : 3 ≤ xs.length ∧ ((m.val < 8 → xs.length = m.val+3) ∧
      (m.val = 8 → 11 ≤ xs.length)) := counted k n j h hh x b m e
  unfold feasible
  by_cases e0 : repeatedSet xs = ∅
  · have u := census c hh
    rw [e0,card_empty] at u
    have v := card_le_univ (owners xs)
    rw [Fintype.card_fin] at v
    omega
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr e0
  obtain ⟨_,h1,h2,_⟩ := returnInfo c hh a (mem_filter.mp ha).2
  omega

theorem impossibleClass (k : Fin 3) (n j h : ℕ) (hh : h ≤ 11)
    (m : Fin 9) (no : ¬ feasible h n m) :
    occurrenceCost (completeClass j h hh m) k n = 0 := by
  have empty (b : Bucket n) (x : Ticket) : ¬completeClass j h hh m k n b x :=
    fun e => no (necessaryClass k n j h hh m b x e)
  simp [occurrenceCost,Masks.ind,empty,avgConst]
#print axioms impossibleClass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
