import Uniform2752InteriorBandDotEntry
import Uniform2752InteriorBandDotAdd
import Uniform2752InteriorBandDotRows
import Uniform2752InteriorBandRowPath

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
open Finset Uniform2752InteriorBandTransport
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1200000

section
def vector (a : List ℕ) (D : ℕ) : Prices := fun i => (a.getD i.val 0 : ℚ) / D

theorem drop_index (a : List ℕ) (i : ℕ) :
    (sel a).getD i 0 = a.getD (2+i) 0 := by
  simp [sel,List.getD,List.getElem?_drop]

theorem dot_linear (a : List ℕ) (D n : ℕ) (z : ℤ) :
    linear (vector a D) n z =
      (dot (sel a) (Uniform2752InteriorBandTransport.coeff n z) : ℚ) / D := by
  let g := fun i x => (sel a).getD (Uniform2752InteriorBandTransport.kind i x) 0
  have eq : dot (sel a) (Uniform2752InteriorBandTransport.coeff n z) =
      ∑ p : Key, g p.1.val p.2.val *
        Uniform2752InteriorBandTransport.entry n z p.1.val p.2.val := by
    rw [(dot_coeff (sel a) n z).2,Fintype.sum_prod_type]
    simp only [cut_keys g n z]
    exact (Fin.sum_univ_eq_sum_range (fun i => ∑ x ∈ range (2^i+1),
      g i x * Uniform2752InteriorBandTransport.entry n z i x) 8).symm
  rw [linear_sum,eq,Nat.cast_sum,Finset.sum_div]
  refine sum_congr rfl fun p _ => ?_
  simp only [integer_entry,vector,integer_kind,Nat.cast_mul,g,drop_index,div_mul_eq_mul_div]
end

section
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
end

def shortMax (rs : List (List ℕ)) (g : Bool) (D : ℕ) :=
  (maxdot (paths g) (jointPrices g rs) : ℚ) / D

def longMax (rs : List (List ℕ)) (D n : ℕ) :=
  (maxdot (lagRows n) (sel (rs.getD (n-9) [])) : ℚ) / D

theorem bounds_of_rows {rs : List (List ℕ)} (ok : fullRows rs) (g : Bool) (D : ℕ) :
    Bounds (pricesAt rs D) g (shortMax rs g D) (longMax rs D) where
  short z h c p := by
    rw [joint_dot D ok h c p]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_maxdot _ (row_mem h c p))) (by positivity)
  long n _ z lo hi := by
    have mem : Uniform2752InteriorBandTransport.coeff n z ∈ lagRows n := by
      refine List.mem_map.mpr ⟨z.toNat,List.mem_range.mpr (by omega),?_⟩
      rw [Int.toNat_of_nonneg lo]
    unfold pricesAt
    rw [dot_linear]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_maxdot _ mem)) (by positivity)

theorem early_eq (rs : List (List ℕ)) (g : Bool) (D : ℕ) :
    early (pricesAt rs D) g = (Uniform2752InteriorBandTransport.early g rs : ℚ) / D := by
  cases g <;> simp [early,Uniform2752InteriorBandTransport.early,pricesAt,vector] <;> ring

theorem transport_eq (rs : List (List ℕ)) (g : Bool) (D : ℕ) :
    early (pricesAt rs D) g + shortMax rs g D + ∑ n ∈ Ico 14 20, longMax rs D n =
      (transport g rs : ℚ) / D := by
  rw [early_eq,shift _ 14 6]
  unfold transport shortMax
  rw [sum_scan (fun k => maxdot (lagRows (14+k)) (sel (rs.getD (5+k) []))) 6,
    Nat.cast_add,Nat.cast_add,Nat.cast_sum,add_div,add_div,Finset.sum_div]
  refine congrArg (fun x : ℚ => (Uniform2752InteriorBandTransport.early g rs : ℚ) / D +
    shortMax rs g D + x) ?_
  refine sum_congr rfl fun i _ => ?_
  unfold longMax
  rw [show 14+i-9 = 5+i by omega]

end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
