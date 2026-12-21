import Uniform2754IncompleteD1Activation
import Uniform2754LatePrefixPool

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix

variable {n t : ℕ} {r : Row} {s : State} {B : Finset (Fin n)} {d : Fin n → ℕ}

def candidates (r : Row) (t : ℕ) (B : Finset (Fin n)) (d : Fin n → ℕ) (a : Bool) :=
  pool (book (phase r t) B d) B a

theorem candidate_iff {a : Bool} {i : Fin n} :
    i ∈ candidates r t B d a ↔ i ∉ B ∧ decide (i ∉ book (phase r t) B d) = a := by
  cases a
  · simp [candidates,pool,and_comm]
  · simp only [candidates,pool,if_true,mem_sdiff,mem_univ,true_and,decide_eq_true_eq]
    exact ⟨fun h => ⟨fun hb => h (book_sub _ _ _ hb),h⟩,And.right⟩

theorem restSize (inv : Inventory r t s B d) {a : Bool} {i : Fin n}
    (first : i ∈ candidates r t B d a) (b : Bool) :
    ((candidates r t B d b).erase i).card = secondSlots r s a b := by
  have size : (candidates r t B d b).card = s.slots r b := pool_size inv b
  unfold secondSlots
  by_cases eq : a = b
  · subst a
    rw [card_erase_of_mem first,size]
    simp
  have off : i ∉ candidates r t B d b := by
    intro h
    exact eq (((candidate_iff.mp first).2).symm.trans (candidate_iff.mp h).2)
  rw [erase_eq_of_notMem off,size]
  cases a <;> cases b <;> simp_all

theorem candidateRate (inv : Inventory r t s B d) (a : Bool) (date dist : ℕ) :
    ∑ i ∈ candidates r t B d a, point r.width date dist (d i == 0) ≤
      s.total r t a date dist (s.slots r a) := by
  rw [←pool_size inv a]
  exact pool_rates inv (Subset.refl _) _ _

theorem pairRate (inv : Inventory r t s B d) (a b : Bool) :
    (∑ i ∈ candidates r t B d a, ∑ u ∈ (candidates r t B d b).erase i,
      point r.width (t+1) 1024 (d i == 0) * point r.width (t+1) 1023 (d u == 0)) ≤
    s.total r t a (t+1) 1024 (s.slots r a) *
      s.total r t b (t+1) 1023 (secondSlots r s a b) := by
  apply ordered_pairs _ _ (fun i => point r.width (t+1) 1024 (d i == 0))
    (fun u => point r.width (t+1) 1023 (d u == 0)) (candidateRate inv a _ _)
  intro i hi
  rw [←restSize inv hi b]
  exact pool_rates inv (erase_subset _ _) _ _

#print axioms candidate_iff
#print axioms pairRate
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
