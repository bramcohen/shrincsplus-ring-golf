import Uniform2754ChainRimBuckets
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Assignment Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000




def Safe (A : Vectors) := ∀ p ∈ A,0 ≤ p.1 ∧ 0 ≤ p.2

theorem mixMono (A : Vectors) (pos : Safe A) (f g : ℕ → ℚ) (le : ∀ i,f i ≤ g i) (j : ℕ) :
    mix A f j ≤ mix A g j := by
  induction A generalizing j with
  | nil => exact le _
  | cons p a ih =>
    have h := pos p (by simp)
    have tail : Safe a := fun t ht => pos t (List.mem_cons_of_mem _ ht)
    rw [mix,mix]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih tail _) h.1)
      (mul_le_mul_of_nonneg_left (ih tail _) h.2)

theorem sleepingNN (n k c j : ℕ) : 0 ≤ mix (sleepers n k) (ChainRim.price c) j := by
  suffices ∀ l : Vectors,Safe l → ∀ i, 0 ≤ mix l (ChainRim.price c) i by
    apply this
    intro p hp
    rcases List.mem_append.mp hp with h|h <;>
      rw [List.eq_of_mem_replicate h] <;> norm_num [unspentFee]
  intro l pos
  induction l with
  | nil => exact ChainRim.nonneg c
  | cons a l ih =>
    intro i
    have h := pos a (by simp)
    have tail : Safe l := fun t ht => pos t (List.mem_cons_of_mem _ ht)
    rw [mix]
    exact add_nonneg (mul_nonneg h.1 (ih tail _)) (mul_nonneg h.2 (ih tail _))

theorem sleepSucc (n k c j : ℕ) :
    mix (sleepers n (k+1)) (ChainRim.price c) j =
      mix (sleepers (n-1) k) (ChainRim.price c) j +
        (8/2048:ℚ)*mix (sleepers (n-1) k) (ChainRim.price c) (j+1) := by
  simp only [sleepers,List.replicate_succ,List.cons_append,mix,unspentFee,Nat.cast_ofNat,
    one_mul,show n-(k+1)=n-1-k by omega]

theorem sleepMono (n k c j : ℕ) :
    mix (sleepers n k) (ChainRim.price c) j ≤ mix (sleepers n (k+1)) (ChainRim.price c) j := by
  induction k generalizing n j with
  | zero =>
    rw [sleepSucc]
    cases n with
    | zero =>
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sleepingNN ..))
    | succ n =>
      simp only [Nat.succ_sub_one]
      rw [show sleepers (n+1) 0 = unspentFee 1 :: sleepers n 0 by simp [sleepers,List.replicate_succ],mix]
      simp only [unspentFee,one_mul,Nat.cast_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (sleepingNN ..))
  | succ k ih =>
    rw [sleepSucc n (k+1),sleepSucc n k]
    exact add_le_add (ih _ _) (mul_le_mul_of_nonneg_left (ih _ _) (by norm_num))

theorem sleepLe (n c : ℕ) {k l : ℕ} (le : k ≤ l) (j : ℕ) :
    mix (sleepers n k) (ChainRim.price c) j ≤ mix (sleepers n l) (ChainRim.price c) j := by
  induction le with
  | refl => exact le_rfl
  | step h ih => exact ih.trans (sleepMono ..)

#print axioms sleepLe
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
