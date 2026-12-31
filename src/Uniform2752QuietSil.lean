import Uniform2752QuietDif
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 400000
def okStep (d : ℕ) (b c : Bool) : Prop := d ≠ 0 ∧ ¬ Excl d b c
def Sil (z0 : ℕ) (c : ℕ → Bool) : ℕ → ℕ → Prop
 | 0, n => n ≠ z0
 | t + 1, n => Sil z0 c t (n / 2) ∧
     okStep (dif (n / 2) (tl z0 c t)) (decide (n % 2 = 1)) (c t)
noncomputable def cntSil (z0 : ℕ) (c : ℕ → Bool) (M t r : ℕ) : ℕ :=
 ∑ n ∈ range (M * 2 ^ t), if Sil z0 c t n ∧ dif n (tl z0 c t) = r then 1 else 0
theorem child_ind (z0 : ℕ) (c : ℕ → Bool) (t r n : ℕ) (b : Bool) :
  (if Sil z0 c (t + 1) (2 * n + b.toNat) ∧ dif (2 * n + b.toNat) (tl z0 c (t + 1)) = r then 1 else 0) =
   (if Sil z0 c t n ∧ OkS (c t) r (dif n (tl z0 c t)) b then 1 else 0) := by
 have hb := toNat_le b
 have hdiv : (2 * n + b.toNat) / 2 = n := by omega
 have hmod : (2 * n + b.toNat) % 2 = b.toNat := by omega
 have hdec : decide ((2 * n + b.toNat) % 2 = 1) = b := by
  rw [hmod]
  cases b <;> rfl
 have hdf : dif (2 * n + b.toNat) (tl z0 c (t + 1)) = ndf (dif n (tl z0 c t)) b (c t) := by
  show dif (2 * n + b.toNat) (2 * tl z0 c t + (c t).toNat) = _
  exact dif_step n (tl z0 c t) b (c t)
 refine if_congr ?_ rfl rfl
 rw [hdf]
 simp only [Sil, hdiv, hdec]
 unfold okStep OkS
 tauto
theorem cntSil_succ (z0 : ℕ) (c : ℕ → Bool) (M t r : ℕ) :
  cntSil z0 c M (t + 1) r = dpStep (c t) (cntSil z0 c M t) r := by
 have hK : M * 2 ^ (t + 1) = 2 * (M * 2 ^ t) := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_left_comm]
 have key : ∀ n : ℕ,
   ((if Sil z0 c (t + 1) (2 * n) ∧ dif (2 * n) (tl z0 c (t + 1)) = r then 1 else 0) +
     (if Sil z0 c (t + 1) (2 * n + 1) ∧ dif (2 * n + 1) (tl z0 c (t + 1)) = r then 1 else 0)) =
   ∑ d ∈ range 2049,
     ((if OkS (c t) r d false then (if Sil z0 c t n ∧ dif n (tl z0 c t) = d then 1 else 0) else 0) +
       (if OkS (c t) r d true then (if Sil z0 c t n ∧ dif n (tl z0 c t) = d then 1 else 0) else 0)) := by
  intro n
  have h0 := child_ind z0 c t r n false
  have h1 := child_ind z0 c t r n true
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at h0 h1
  rw [h0, h1, Finset.sum_add_distrib]
  have hD := dif_lt n (tl z0 c t)
  have hsingle : ∀ b : Bool, ∑ d ∈ range 2049,
    (if OkS (c t) r d b then (if Sil z0 c t n ∧ dif n (tl z0 c t) = d then 1 else 0) else 0) =
    (if Sil z0 c t n ∧ OkS (c t) r (dif n (tl z0 c t)) b then 1 else 0) := by
   intro b
   rw [Finset.sum_eq_single (dif n (tl z0 c t))]
   · by_cases hs : Sil z0 c t n <;> by_cases ho : OkS (c t) r (dif n (tl z0 c t)) b <;> simp [hs, ho]
   · intro d _ hd
     have hne : ¬ (dif n (tl z0 c t) = d) := fun h => hd h.symm
     simp [hne]
   · intro h
     exact absurd (Finset.mem_range.mpr hD) h
  rw [hsingle false, hsingle true]
 unfold dpStep
 simp only [cntSil]
 rw [hK, sum_two_mul_range, Finset.sum_congr rfl (fun n _ => key n), Finset.sum_comm]
 refine Finset.sum_congr rfl (fun d _ => ?_)
 rw [Finset.sum_add_distrib]
 congr 1
 · by_cases h : OkS (c t) r d false <;> simp [h]
 · by_cases h : OkS (c t) r d true <;> simp [h]
#print axioms child_ind
#print axioms cntSil_succ
end Short2755.Primary.RootGame.Alias29.Reentry
