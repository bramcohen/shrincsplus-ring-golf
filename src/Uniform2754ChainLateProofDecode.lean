import Uniform2754ChainLateProofCount
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open Cover Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

theorem low (h : ℕ) (l r : ℤ) (n N : ℕ) (hh : h ≤ 11) (hn : n ≤ 31) (le : n ≤ N) :
    packed h l r N % radix^n = packed h l r n := by
  induction N, le using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (bounded _ _ _ _ hh hn)
  | succ N hN ih =>
    have d : radix^n ∣ count h N l r * radix^N :=
      dvd_mul_of_dvd_right (pow_dvd_pow radix hN) _
    rw [packed,sum_range_succ,Nat.add_mod,Nat.mod_eq_zero_of_dvd d,add_zero,Nat.mod_mod]
    exact ih

def digit (v m : ℕ) := v % radix^(m+1) / radix^m

theorem decode (h : ℕ) (l r : ℤ) (m : ℕ) (hh : h ≤ 11) (hm : m ≤ 30) :
    digit (packed h l r 31) m = count h m l r := by
  have a := bounded h l r m hh (by omega)
  unfold packed at a
  rw [digit,low h l r (m+1) 31 hh (by omega) (by omega),packed,sum_range_succ,
    Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < radix) _),
    Nat.div_eq_of_lt a,zero_add]

theorem join (h : ℕ) (l r : ℤ) (hh : h ≤ 11) :
    packed h l r 31 = (if r=size h then 1 else 0) +
      radix * ∑ i ∈ range h, if Cover.legal h l r i then
        packed h r (R h i (tile h r i).2) 31 % radix^30 else 0 := by
  rw [recurrence h l r 30]
  simp_rw [low h _ _ 30 31 hh (by decide) (by decide)]

theorem general (h m : ℕ) (hh : h ≤ 11) (hm : m ≤ 30) :
    (templates h m).card ≤ digit (packed h (-1) 0 31) m := by
  rw [decode _ _ _ _ hh hm]
  refine le_trans ?_ (monotone 0 h (min h (m-1)) m (-1) 0 (min_le_left ..))
  rw [←lengthBranches]
  refine (card_le_card ?_).trans (List.toFinset_card_le _)
  intro g hg
  exact List.mem_toFinset.mpr (includeRoutes (List.mem_toFinset.mp hg) (fun z _ => Nat.zero_le _))
#print axioms general
#print axioms join
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
