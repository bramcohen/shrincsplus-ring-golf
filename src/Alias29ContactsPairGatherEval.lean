import Alias29ContactsPairChannelEval
import Alias29ContactsPairRankBits
import Alias29ContactsPairRankEval
import Alias29ContactsPairGatherCore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11500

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
