import Alias29ContactsPairGather
import Alias29ContactsPairRankLiteEq
import Alias29ContactsPairRankCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11500
section
theorem seriesEq (x L : ℕ) : PairLite.series x L = ∑ k ∈ range (L+1), x^k := by
  induction L with
  | zero => simp [PairLite.series]
  | succ j ih =>
    rw [sum_range_succ',PairLite.series,ih,mul_sum]
    simp only [pow_succ',pow_zero]
    rw [add_comm]

variable (u b k : ℕ) (n : Bool → ℕ) (v : Bool) (t : Quad) (R T L : ℕ) (m d : Mask)
theorem powerCenter :
    codeTerm u b k n m v t R =
      codeTerm u b 0 n m v t R *
        (booth u b (fun _ => false) .centered none v t R none)^k := by
  simp only [codeTerm,pow_zero]
  ring

theorem seriesRank (h : ∀ j,t j≤cap b+1) :
    (∑ k ∈ range (L+1), codeTerm u b k n m v t R * T^k) =
      PairLite.calcTerm u b 0 n v R (masksEquiv m) (t 0) (t 1) (t 2) (t 3) *
      PairLite.series (T*PairLite.center b R (t 0) (t 1) (t 2) (t 3)) L := by
  have z : PairLite.center = center := by
    funext a c x y w s
    simp only [PairLite.center,center,cntFast];rfl
  rw [termLite,←calcTermEq,←manualEq u b 0 n v t R m h,seriesEq,z,←centerEq,
    ←centerDigitsEq b t R u v h,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [powerCenter u b j,mul_pow]
  ring

theorem sumPower :
    (∑ k ∈ range (L+1), integralCode u b k n m v d R * (T:ℤ)^k) =
      PairLite.summed u b n v R T L (masksEquiv m) (masksEquiv d) := by
  simp only [integralCode,sum_mul]
  rw [sum_comm]
  conv_lhs =>
    arg 2; ext y
    rw [sum_comm]
  simp only [PairLite.summed,totalLite]
  apply projectBounded b (fun t x => ∑ k ∈ range (L+1),
    orientInt d x * (codeTerm u b k n m v t R:ℤ) * (T:ℤ)^k)
  intro a h
  have z : orientInt d (markSlot b a) =
      PairLite.calcOrient b (masksEquiv d) (a 0) (a 1) (a 2) (a 3) := by
    rw [signProductEq];rfl
  simp only [mul_assoc,←mul_sum,z,←Nat.cast_pow,←Nat.cast_mul,←Nat.cast_sum,
    seriesRank u b n v a R T L m h]
  split
  · rename_i e;rw [e,zero_mul]
  rfl
#print axioms sumPower
end

variable (u b k : ℕ) (n : Bool → ℕ) (v : Bool) (R T L : ℕ) (m d : Mask)
theorem freeAtEq :
    PairLite.freeAt u b k n v R (masksEquiv m) = freeCode u b k n m v R := by
  unfold PairLite.freeAt freeCode
  simp only [termLite,manualEq u b k n v _ R m (fun _ => le_rfl),calcTermEq]
  rfl

theorem natLift :
    (natCode u b k n m v d R:ℤ) = integralCode u b k n m v d R := by
  have h := (panelInt u b k n m v d R).trans (natEq u b k n m v d R).symm
  exact_mod_cast h.symm

theorem gatheredEq :
    PairLite.gathered u b n v R T L (masksEquiv m) (masksEquiv d) =
      poly (L+1) T (fun k => natCode u b k n m v d R) := by
  rw [PairLite.gathered,freeAtEq]
  split
  · rename_i z
    symm
    apply sum_eq_zero
    intro j _
    have y : freeCode u b j n m v R = 0 := by
      rw [freeCode,powerCenter u b j,←mul_assoc,←freeCode,z,zero_mul]
    have p := single_le_sum (f:=fun w => natCode u b j n m v w R)
      (fun _ _ => Nat.zero_le _) (mem_univ d)
    rw [natTotal,y] at p
    simp only [Nat.eq_zero_of_le_zero p,zero_mul]
  rw [←sumPower]
  simp only [←natLift,←Nat.cast_pow,←Nat.cast_mul,←Nat.cast_sum,Int.toNat_natCast,poly]

theorem gatheredBits (a c : Masks.Mask) :
    PairLite.gathered u b n v R T L a c =
      poly (L+1) T (fun k => natCode u b k n (fromBits a) v (fromBits c) R) := by
  simpa only [fromBits,Equiv.apply_symm_apply] using
    gatheredEq u b n v R T L (fromBits a) (fromBits c)

theorem thinCode :
    natCode u b k n m true d R ≤ natCode u b k n m false d R := by
  rw [←polyUnit,←polyUnit]
  exact sum_le_sum fun s hs => Nat.mul_le_mul_right _ (thinSmaller u b k n m d s (mem_range.mp hs))

theorem quoteEq (i a c r out : Bool) (tag : Fin 3) :
    PairLite.quoted u b n R T L i a c r out tag.val =
      poly (L+1) T (fun k => lineItem (fromBits ![i,a,c,r])
        (natCode u b k n (fromBits ![i,a,c,r]) false (fromBits ![a,c,r,out]) R)
        (natCode u b k n (fromBits ![i,a,c,r]) true (fromBits ![a,c,r,out]) R) tag) := by
  rw [linePoly _ _ _ _ _ _ (fun j _ => thinCode u b j n R _ _),simpleLineEq,
    ←gatheredBits,←gatheredBits]
  have f (p q s t : Bool) : (fun j : Fin 4 =>
      if j.val=0 then p else if j.val=1 then q else if j.val=2 then s else t) =
      (![p,q,s,t]:Masks.Mask) := by funext j;fin_cases j <;> rfl
  simp only [PairLite.quoted,f,simpleLine]
  fin_cases tag <;> rfl
#print axioms quoteEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
