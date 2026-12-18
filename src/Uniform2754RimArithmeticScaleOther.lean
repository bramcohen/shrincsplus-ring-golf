import Uniform2754RimArithmeticScaleAvoid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardPack
set_option maxHeartbeats 1400000

inductive Kind where
  | near | far | target | sibling

def describe (g q : GuardRank) : Kind → Pattern
  | .near =>
    [(false,false,false),(false,false,false),(q.j ≥ g.j,q.k ≥ g.k,false),
     (true,q.j = 13 ∧ g.k = 0,false)]
  | .far =>
    [(false,false,true),(false,false,true),(false,false,q.i ≥ g.i),(false,false,q.i ≥ g.i)]
  | .target =>
    [(false,q.k ≥ g.k,false),(false,q.k ≥ g.k,false),
     (false,q.j = 13 ∧ g.k = 0,false),(false,q.j = 13 ∧ g.k = 0,false)]
  | .sibling =>
    [(true,false,false),(true,false,false),(q.j ≥ g.j,false,false),(q.j ≥ g.j,false,false)]

def read (m : ℕ) (z : Sym) : ℕ := (passed [z.1,z.2.1,z.2.2,z.2.2] m).toNat

def count (g q : GuardRank) (k : Kind) (m : ℕ) := ((describe g q k).map (read m)).sum

def pack (g q : GuardRank) (k : Kind) :=
  ((describe g q k).map fun z => bits z.1 z.2.1 z.2.2).sum

theorem count_bound (g q : GuardRank) (k : Kind) (m : ℕ) : count g q k m ≤ 4 := by
  have h (L : Pattern) : (L.map (read m)).sum ≤ L.length := by
    induction L with
    | nil => simp
    | cons z L ih =>
      have r : read m z ≤ 1 := by
        unfold read
        exact Bool.toNat_le _
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have len : (describe g q k).length = 4 := by cases k <;> rfl
  exact (h _).trans len.le

theorem pack_eq (g q : GuardRank) (k : Kind) (m : ℕ) (hm : m < 16) :
    digit (pack g q k) m = count g q k m := by
  unfold pack
  rw [digit_sum]
  · simp only [bits_eq _ _ _ m hm,count]
    rfl
  intro i hi
  simp only [bits_eq _ _ _ i (by omega)]
  exact (count_bound g q k i).trans_lt (by decide)

theorem weighted_eq (g q : GuardRank) (k : Kind) (m : ℕ) (hm : m < 16) (hw : q.w ≤ 4) :
    digit (q.w * pack g q k) m = q.w * count g q k m := by
  have r (n : ℕ) : ((List.range q.w).map fun _ => n).sum = q.w * n := by
    simp
  rw [←r, digit_sum]
  · simp only [pack_eq _ _ _ _ hm,r]
  intro i hi
  rw [r,pack_eq _ _ _ _ (by omega)]
  exact (Nat.mul_le_mul hw (count_bound g q k i)).trans_lt (by decide)

def side (g : GuardRank) (k : Kind) :=
  (guardRanks.map fun q => q.w * pack g q k).sum

theorem side_eq (g : GuardRank) (k : Kind) (m : ℕ) (hm : m < 16) :
    digit (side g k) m = (guardRanks.map fun q => q.w * count g q k m).sum := by
  have e (i : ℕ) (hi : i < 16) :
      (guardRanks.map fun q => digit (q.w * pack g q k) i) =
      (guardRanks.map fun q => q.w * count g q k i) := by
    apply List.map_congr_left
    exact fun q hq => weighted_eq g q k i hi (of_decide_eq_true (List.all_eq_true.mp allWeights q hq))
  unfold side
  rw [digit_sum]
  · rw [e m hm]
  intro i hi
  rw [e i (by omega)]
  have h (L : List GuardRank) :
      (L.map fun q => q.w * count g q k i).sum ≤ (L.map GuardRank.w).sum * 4 := by
    induction L with
    | nil => simp
    | cons q L ih =>
      simp only [List.map_cons,List.sum_cons,add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (count_bound g q k i)) ih
  have eq := h guardRanks
  rw [rankSanity.1] at eq
  exact eq.trans_lt (by decide)
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardPack
