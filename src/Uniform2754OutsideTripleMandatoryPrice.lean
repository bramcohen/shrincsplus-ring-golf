import Uniform2754OutsideTripleMandatoryRelease
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Mandatory
open Contacts Cover Batch Paths Finset
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

def units (n : ℕ) (wide : Bool) : ℚ :=
  if n < 9 then 0 else if n = 9 then (if wide then 4 else 0)
  else if n = 10 then 2 else 1

theorem rate {d : ℕ} {b : Bool} (lo : 9 ≤ d) (h : b=false → 10 ≤ d) :
    Partial.siteRate d ≤ units d b / 2048 := by
  by_cases e : d = 9
  · subst d
    have hb : b=true := by cases b <;> simp_all
    rw [hb];decide +kernel
  by_cases t : d = 10
  · subst d;cases b <;> decide +kernel
  rw [units,if_neg (by omega),if_neg e,if_neg t,Partial.siteRate]
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast ceilingPower (by omega : 11 ≤ d) le_rfl

variable {X : Type} {p : X → Path} {w : Path} {S T : Finset X} {M : ℚ}
    {j s c : ℕ} {x : ℤ} {b : Bool}

def marked (w z : Path) (j c : ℕ) (x : ℤ) :=
  (FrameOf.mk (Sibling w j) (!w.dir j)).marker (unitTape z) (j+1) c x ()

theorem occupied (lo : s ≤ j) (hc : c ≤ 1) (endtime : j+1+c ≤ 44)
    (old : Sparse p blank S (s+1) M) (sub : T ⊆ S)
    (start : ∀ z ∈ T, Release (unitTape (p z)) w s () b)
    (stop : ∀ z ∈ T, marked w (p z) j c x) :
    Sparse p blank T (j+1+c) (M * (units (j+1+c-(s+1)) b / 2048)) := by
  by_cases e : T.Nonempty
  · obtain ⟨y,hy⟩ := e
    have ages := released lo hc (start y hy) (stop y hy)
    have same (z : X) (hz : z ∈ T) : (p z).site (s+1) = (p y).site (s+1) := by
      have h := (start z hz).symm.trans (start y hy)
      apply Fin.ext
      simp only [unitTape] at h
      have := ((p z).site (s+1)).isLt
      have := ((p y).site (s+1)).isLt
      omega
    have fixed (z : X) (hz : z ∈ T) : (p z).site (j+1+c) = (p y).site (j+1+c) :=
      determined (stop z hz).2.2 (stop y hy).2.2
    exact sparseMono p (Partial.pin old sub (by omega) endtime same fixed) (Subset.refl _)
      (mul_le_mul_of_nonneg_left (rate ages.1 ages.2) (sparseNonneg p old))
  intro U u _
  rw [show U=∅ from eq_empty_of_forall_notMem fun y hy => e ⟨y,u hy⟩,
      card_empty,Nat.cast_zero,zero_mul]
  apply mul_nonneg (sparseNonneg p old)
  unfold units
  split_ifs <;> norm_num

theorem initialRate {k t : ℕ} (lo : 11 ≤ k+t) (hu : 1 < 2^k) :
    Partial.startPin (2^k) 0 t .pending ≤ ((2^k:ℕ):ℚ) / (↑(2^k-1:ℕ):ℚ) / 2048 := by
  have up := ceilingPower lo (le_refl _)
  rw [pow_add] at up
  have v := Nat.mul_le_mul_right (2^11) (Nat.sub_le (ceiling (2^k*2^t)) (2^t/2049))
  have z : 0 < ((2^k-1:ℕ):ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hu
  rw [Partial.startPin,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have g : ((ceiling (2^k*2^t)-2^t/2049:ℕ):ℚ) * 2048 ≤ (↑(2^k:ℕ):ℚ) * 2^t := by
    exact_mod_cast v.trans up
  convert mul_le_mul_of_nonneg_right g z.le using 1 <;> ring

#print axioms occupied
#print axioms initialRate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Mandatory
