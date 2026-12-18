import Uniform2754RimArithmeticScaleDigits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
namespace GuardPack
set_option maxHeartbeats 1600000

def entry (g q : GuardRank) : ℕ :=
  q.w * mix (q.j ≥ g.j) (q.k ≥ g.k) (q.i ≥ g.i) (q.j = 13 ∧ g.k = 0)

def packed (g : GuardRank) : ℕ := (guardRanks.map (entry g)).sum

theorem allWeights : (guardRanks.all fun q => decide (q.w ≤ 4)) = true := by decide +kernel

theorem entry_eq (g q : GuardRank) (hq : q ∈ guardRanks) (m : ℕ) (hm : m < 16) :
    digit (entry g q) m = q.w * (2 * (passed [false,false,true,true] m).toNat +
      (passed [decide (q.j ≥ g.j),decide (q.k ≥ g.k),decide (q.i ≥ g.i),decide (q.i ≥ g.i)] m).toNat +
      (passed [true,decide (q.j = 13 ∧ g.k = 0),decide (q.i ≥ g.i),decide (q.i ≥ g.i)] m).toNat) :=
  mix_eq _ _ _ _ _ _ (of_decide_eq_true (List.all_eq_true.mp allWeights q hq)) hm

theorem avoid_eq (g : GuardRank) (m : ℕ) (hm : m < 16) :
    centerAvoid g m = digit (packed g) m := by
  unfold packed
  rw [digit_sum]
  · unfold centerAvoid
    congr 1
    apply List.map_congr_left
    intro q hq
    exact (entry_eq g q hq m hm).symm
  intro i hi
  have e (L : List GuardRank) (h : ∀ q ∈ L, q ∈ guardRanks) :
      (L.map fun q => digit (entry g q) i).sum ≤ 4 * (L.map GuardRank.w).sum := by
    induction L with
    | nil => simp
    | cons q L ih =>
      have z := ih (fun q hq => h q (by simp [hq]))
      have b (a b c : Bool) : q.w * (2*a.toNat+b.toNat+c.toNat) ≤ 4*q.w := by
        cases a <;> cases b <;> cases c <;> simp <;> omega
      simp only [List.map_cons,List.sum_cons,entry_eq g q (h q (by simp)) i (by omega),mul_add 4 q.w]
      exact Nat.add_le_add (b _ _ _) z
  have h := e guardRanks (fun q hq => hq)
  rw [rankSanity.1] at h
  omega

def weigh (c : ℕ) (z : ℕ × ℕ) : ℤ :=
  (z.1:ℤ) * (4 * sift (fun m => (digit z.2 m : ℤ)^c))

theorem packed_eq (c : ℕ) :
    centerGuard c =
    ((guardRanks.map fun g => (g.w,packed g)).map (weigh c)).sum * 1020^(78-c) := by
  simp only [centerGuard,List.map_map,Function.comp_def,weigh]
  apply congrArg (fun z : List ℤ => z.sum * 1020^(78-c))
  apply List.map_congr_left
  intro g _
  unfold sift
  apply congrArg (fun z : List ℤ => (g.w:ℤ) * (4 * z.sum))
  apply List.map_congr_left
  intro i hi
  simp only [avoid_eq g i (List.mem_range.mp hi)]
end GuardPack
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
