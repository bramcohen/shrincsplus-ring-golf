import Uniform2754ChainLateProofSatCloseJob

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 1800000

def Store.withPool (S : Store) (p : Bool → ℕ → ℕ) : Store := {S with pool := p}

theorem Bank.withPool {B : Bank} {S : Store} {n : ℕ} (h : B.Correct (S.page n))
    (lim : ∀ r < B.size, B.total r ≤ 10) (p : Bool → ℕ → ℕ) :
    B.Correct ((S.withPool p).page n) := by
  intro r hr
  have eq : B.values ((S.withPool p).page n) r = B.values (S.page n) r := by
    funext q
    have le := Nat.le_of_lt_succ (Nat.mod_lt q (Nat.succ_pos (B.total r)))
    have no := not_lt.mpr (le.trans (lim r hr))
    simp only [values,entry,Seed.gain,if_neg no]
    rfl
  simp only [eq]
  exact h r hr

theorem Page.withPoolSmall {S : Store} {n : ℕ} {p : Bool → ℕ → ℕ}
    (s : (S.page n).Small) (small : ∀ i, ∀ k ≤ n, p i k ≤ 2^288) :
    ((S.withPool p).page n).Small := by
  refine ⟨s.1,?_⟩
  intro i k
  simp only [Store.page,Store.withPool]
  split
  · exact small i k (by assumption)
  exact Nat.zero_le _

def clippedTail (R : PoolRates) (V : Page) (u b n : ℕ) : Tail :=
  fun i k c => if n-k < c then 0 else R.tail V u b n i k c

theorem clipped_eq (R : PoolRates) (V : Page) (u b n : ℕ) :
    clippedTail R V u b n = R.tail V u b n := by
  funext i k c
  unfold clippedTail
  split
  · rename_i h
    rw [PoolRates.tail,sumRow]
    symm
    exact sum_eq_zero fun d hd => if_neg (by have := mem_range.mp hd;omega)
  rfl

#print axioms Bank.withPool
#print axioms clipped_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
