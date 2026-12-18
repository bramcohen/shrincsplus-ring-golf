import Uniform2754ChainRepairSixPair
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Fees
variable {J g i : ℕ} {x y : Wide.Ticket} {v w : Pay}

def strand (v : Pay) (j i : ℕ) :=
  v false * (if i=j then 1 else 0) + v true * (if i=j+1 then 1 else 0)

theorem unitNN (i j : ℕ) : 0≤unit i j := by unfold unit;split <;> norm_num

theorem strandBound (v0 : PaidFor s J g x v) (j i : ℕ) :
    hit s J g x false * unit i j + hit s J g x true * unit i (j+1)
        ≤ (strand v j i:ℚ)/resolution := by
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_right (v0 false) (unitNN _ _))
    (mul_le_mul_of_nonneg_right (v0 true) (unitNN _ _))) ?_
  apply le_of_eq
  unfold strand unit
  split_ifs <;> first | (exfalso; omega) | (push_cast; ring)

theorem oneBound (v0 : PaidFor s J g x v) (i : ℕ) :
    item s J g 1 i [x] ≤ ((onePay v i *resolution:ℕ):ℚ)/(resolution:ℚ)^2 := by
  have r : (0:ℚ)<resolution := by exact_mod_cast resolutionPos
  rw [oneEq,Nat.cast_mul,pow_two,mul_div_mul_right _ _ (ne_of_gt r)]
  exact strandBound v0 0 i

theorem pairBound (v0 : PaidFor s J g x v) (w0 : PaidFor s J (g-x.credit J) y w)
    (a : x.j≠0) (i : ℕ) :
    item s J g 2 i [x,y]≤(pairPay v w i:ℚ)/(resolution:ℚ)^2 := by
  rw [pairEq _ _ _ _ _ _ a]
  have q (b : Bool) (j : ℕ) :
      hit s J (g-x.credit J) y b *
        (hit s J g x false*unit i j+hit s J g x true*unit i (j+1)) ≤
      ((w b * strand v j i:ℕ):ℚ)/(resolution:ℚ)^2 := by
    refine le_trans (mul_le_mul (w0 b) (strandBound v0 j i) ?_ (by positivity)) ?_
    · exact add_nonneg (mul_nonneg (hitNN ..) (unitNN ..)) (mul_nonneg (hitNN ..) (unitNN ..))
    rw [div_mul_div_comm,Nat.cast_mul,pow_two]
  refine le_trans (add_le_add (q false 0) (q true 1)) ?_
  rw [←add_div,←Nat.cast_add]
  exact le_rfl
#print axioms pairBound
end Fees

end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

