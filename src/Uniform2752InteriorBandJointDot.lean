import Uniform2752InteriorBandDotLinear
import Uniform2752InteriorBandDotRows
import Uniform2752InteriorBandRowPath

/-! Apply one shared maximum over the allowed short paths.
The guard's lag-nine column stays inside this maximum. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
open Finset Uniform2752InteriorBandTransport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def pricesAt (rs : List (List ℕ)) (D n : ℕ) := vector (rs.getD (n-9) []) D

def fullRows (rs : List (List ℕ)) := ∀ i < 11, (rs.getD i []).length = 10

variable {rs : List (List ℕ)} (D : ℕ) {g : Bool} {z : ℤ}

theorem joint_dot (ok : fullRows rs) (h : initial g z) (c : Fin 16) (p : Bool) :
    joint (pricesAt rs D) g (path z c p) =
      (dot (jointPrices g rs) (pathRow g z.toNat c.val (g && p)) : ℚ) / D := by
  let a := fun i => sel (rs.getD (i+1) [])
  let r := fun i => Uniform2752InteriorBandTransport.coeff (10+i)
    (colB i z.toNat (c.val % 2^(i+1)))
  have e : (∑ n ∈ Ico 10 14, linear (pricesAt rs D n) n (path z c p n)) =
      (dot ((List.range 4).flatMap a) ((List.range 4).flatMap r) : ℚ) / D := by
    have len (i : ℕ) (hi : i < 4) : (a i).length = (r i).length := by
      unfold a r
      rw [(dot_coeff [] _ _).1]
      rw [sel,List.length_drop,ok (i+1) (by omega)]
    rw [shift _ 10 4,(dot_blocks a r 4 len).2,Nat.cast_sum,Finset.sum_div]
    refine sum_congr rfl fun i hi => ?_
    unfold pricesAt a r
    rw [dot_linear,row_at h c p i (mem_range.mp hi),show 10+i-9 = i+1 by omega]
  rw [joint,e,jointPrices,pathRow]
  cases g with
  | false => simp [a,r]
  | true =>
    simp only [if_true]
    rw [dot_append _ _ _ _ (by rw [(dot_coeff [] _ _).1]; rw [sel,List.length_drop,ok 0 (by decide)]),
      Nat.cast_add,add_div,row_nine h c p]
    unfold pricesAt
    rw [dot_linear]

#print axioms joint_dot
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
