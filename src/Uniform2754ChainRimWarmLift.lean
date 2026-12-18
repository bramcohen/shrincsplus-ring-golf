import Uniform2754ChainRimWarmLabels
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Assignment Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

/-- Clamping never changes a physical list. It makes the comparison monotone
also on formal terms where the selected counts are incompatible. -/
def sleepers (t n k : ℕ) := tiers n k (min k t)

theorem sleepEq {t n k : ℕ} (h : t ≤ k) : sleepers t n k = tiers n k t :=
  by rw [sleepers,min_eq_right h]

theorem sleepingNN (t n k c j : ℕ) : 0 ≤ mix (sleepers t n k) (ChainRim.price c) j := by
  suffices ∀ l : Vectors,Safe l → ∀ i, 0 ≤ mix l (ChainRim.price c) i by
    apply this
    intro p hp
    simp only [sleepers,tiers,List.mem_append] at hp
    rcases hp with h|h|h <;>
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

theorem sleepSucc (t n k c j : ℕ) :
    mix (sleepers t n (k+1)) (ChainRim.price c) j =
      mix (sleepers (t-1) (n-1) k) (ChainRim.price c) j +
        ((if t=0 then 4 else 8)/2048:ℚ)*
          mix (sleepers (t-1) (n-1) k) (ChainRim.price c) (j+1) := by
  have e : n-(k+1) = n-1-k := by omega
  cases t with
  | zero => simp [sleepers,tiers,e,List.replicate_succ,mix,unspentFee]
  | succ t =>
    have h : min (k+1) (t+1) = min k t + 1 := by omega
    simp [sleepers,tiers,h,e,List.replicate_succ,mix,unspentFee]

theorem sleepMono (t n k c j : ℕ) :
    mix (sleepers t n k) (ChainRim.price c) j ≤ mix (sleepers t n (k+1)) (ChainRim.price c) j := by
  have h (v : ℕ) : (1/2048:ℚ) ≤ (if v=0 then 4 else 8)/2048 := by split <;> norm_num
  have nn (v : ℕ) := le_trans (by norm_num : (0:ℚ) ≤ 1/2048) (h v)
  induction k generalizing t n j with
  | zero =>
    rw [sleepSucc]
    cases n with
    | zero =>
      exact le_add_of_nonneg_right (mul_nonneg (nn t) (sleepingNN ..))
    | succ n =>
      simp only [Nat.succ_sub_one]
      rw [show sleepers t (n+1) 0 = unspentFee 1 :: sleepers (t-1) n 0 by
        simp [sleepers,tiers,List.replicate_succ],mix]
      simp only [unspentFee,one_mul,Nat.cast_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (h t) (sleepingNN ..))
  | succ k ih =>
    rw [sleepSucc t n (k+1),sleepSucc t n k]
    exact add_le_add (ih _ _ _) (mul_le_mul_of_nonneg_left (ih _ _ _) (nn t))

theorem sleepLe (t n c : ℕ) {k l : ℕ} (le : k ≤ l) (j : ℕ) :
    mix (sleepers t n k) (ChainRim.price c) j ≤ mix (sleepers t n l) (ChainRim.price c) j := by
  induction le with
  | refl => exact le_rfl
  | step h ih => exact ih.trans (sleepMono ..)

theorem priceAllHot (t n k c j : ℕ) :
    mix (sleepers t n k) (ChainRim.price c) j ≤
      mix (ChainRim.sleepers n k) (ChainRim.price c) j := by
  induction k generalizing t n j with
  | zero => simp [sleepers,tiers,ChainRim.sleepers]
  | succ k ih =>
    rw [sleepSucc,ChainRim.sleepSucc]
    exact add_le_add (ih ..) (mul_le_mul (by split <;> norm_num) (ih ..)
      (sleepingNN ..) (by norm_num))

/-- The surviving hot budget is independent of which common owners the menus select. -/
theorem noClip {t n k : ℕ} (ht : t ≤ k) {A : Vectors} (p : A.Perm (tiers n k t)) :
    A.Perm (sleepers t n k) := by rw [sleepEq ht]; exact p

/-- The three integer recurrences implemented in the C++ terminal table. -/
def atRates (low medium hot c j : ℕ) :=
  mix (tiers (low+medium+hot) (medium+hot) hot) (ChainRim.price c) j

theorem rootAt (c j : ℕ) : atRates 0 0 0 c j = ChainRim.price c j := by rfl
theorem lowAt (l c j : ℕ) :
    atRates (l+1) 0 0 c j = atRates l 0 0 c j + atRates l 0 0 c (j+1) / 2048 := by
  simp [atRates,tiers,List.replicate_succ,mix,unspentFee]
  ring
theorem mediumAt (l m c j : ℕ) :
    atRates l (m+1) 0 c j = atRates l m 0 c j + atRates l m 0 c (j+1) / 512 := by
  simp [atRates,tiers,List.replicate_succ,mix,unspentFee]
  ring
theorem hotAt (l m t c j : ℕ) :
    atRates l m (t+1) c j = atRates l m t c j + atRates l m t c (j+1) / 256 := by
  simp [atRates,tiers,List.replicate_succ,mix,unspentFee,
    show l+m+(t+1)-(m+(t+1))=l by omega,show l+m+t-(m+t)=l by omega]
  ring

