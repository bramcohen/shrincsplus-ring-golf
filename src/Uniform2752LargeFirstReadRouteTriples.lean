import Uniform2752LargeFirstReadRouteAge
import Uniform2752InteriorBandTriples
import Uniform2752InteriorBandRoundPrice

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

open Uniform2752InteriorBandSieveUpperRef (B ceildiv upperRef)
namespace Column

def allowedThree (k : Fin 3) (j z : ℕ) :=
  triples.filter fun xs => nearTag xs = z ∧ ∀ x ∈ xs, 7-k.val ≤ j+1+x.1.val

theorem three_card (k : Fin 3) (j z : ℕ) :
    (allowedThree k j z).card =
      if z = 1 then (if 6-k.val-j = 0 then 1 else 0)
      else if z = 2 then 2-(6-k.val-j) else 0 := by
  have left : nearTag [(0,0),(1,1),(1,2)] = 2 := by
    norm_num [nearTag,Profile.tag,Direct.near,Finset.filter_insert,filter_singleton]
  have right : nearTag [(1,0),(1,1),(0,1)] = 1 := by
    norm_num [nearTag,Profile.tag,Direct.near,Finset.filter_insert,filter_singleton]
  have both : nearTag [(1,0),(1,1),(1,2)] = 2 := by
    norm_num [nearTag,Profile.tag,Direct.near,Finset.filter_insert,filter_singleton]
  have hk : k.val < 3 := k.isLt
  unfold allowedThree
  rw [triples]
  simp only [filter_insert,filter_singleton,left,right,both,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,and_true,Fin.val_zero,Fin.val_one]
  split_ifs <;> first | omega | (norm_num <;> omega)

def tripleBase (r : ℕ) := ceildiv (r*(r-1)*(r-2)*SCALE) (B^3)

private theorem triple_entry (x f z : ℕ) :
    (if z = 1 then (if f = 0 then 1 else 0) else if z = 2 then 2-f else 0) * x =
      [0,if f = 0 then x else 0,x*(2-f)].getD z 0 := by
  match z with
  | 0 => simp
  | 1 => by_cases h : f = 0 <;> simp [h]
  | 2 => simp [Nat.mul_comm]
  | n+3 => simp [List.getD_eq_getElem?_getD]

theorem three_front (q : ℕ) (k : Fin 3) (r j z : ℕ) :
    (allowedThree k j z).card * tripleBase r =
      (upperRef q r (6-k.val-j) true (FirstBooks.K q)).getD z 0 := by
  rw [three_card]
  exact triple_entry (tripleBase r) (6-k.val-j) z

#print axioms three_front
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
