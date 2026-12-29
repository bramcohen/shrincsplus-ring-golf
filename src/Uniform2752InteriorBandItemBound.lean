import Uniform2752InteriorBandPrescribed
import Uniform2752InteriorBandShapeProd
import Uniform2752InteriorBandScaled
import Uniform2752InteriorBandLineValue
import Uniform2752InteriorBandBuckets

/-! One term's exact selection contributes to the queried bucket.
The remaining entries only add nonnegative charges. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
open Uniform2752InteriorBandTariff Grid Parts
open Uniform2752InteriorBandPrice (prodAt)
set_option autoImplicit false

def contribution (K : Consts) (x j : List ℕ) (t : Pair) :=
  ((Loop.bucket (keyOf j) (entries K t)).map (charge x)).sum

theorem codes {J : List ℕ} (vj : regular J) : ∀ i ∈ J.map code, i < 8 := by
  intro i hi
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
  have e := Fees.code_width (idx b)
  rw [vj b hb] at e
  rw [e]
  exact (idx b).isLt

theorem one_item (K : Consts) (x : List ℕ) (t : Pair) {J L : List ℕ} {n : ℕ}
    (p : L.Perm J) (mem : (L,n) ∈ (parts t.1).drop 1) :
    charge x (item K t (L,n)) ≤ contribution K x (J.map code) t := by
  have h : item K t (L,n) ∈ Loop.bucket (keyOf (J.map code)) (entries K t) :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,mem,rfl⟩,beq_iff_eq.mpr (same_key (p.map code))⟩
  exact List.single_le_sum (fun a _ => Nat.zero_le a) _ (List.mem_map_of_mem h)

theorem integer_bound (K : Consts) (v x : List ℕ) (t : Pair) (J : List ℕ)
    (dvd : Divides K) (up : ∀ i, v.getD i 0 ≤ x.getD (K.groups.getD i 0) 0)
    (ord : t.1.Pairwise (· ≤ ·)) (ok : regular t.1)
    (vj : regular J) (ne : J ≠ []) (le : vector J ≤ vector t.1) :
    K.common ^ J.length *
      (t.2 * K.unit^(4-t.1.length) * ways (peak (vector t.1)) (vector t.1) (vector J) *
        prodAt v (t.1.map code)) ≤
      prodAt K.shape (J.map code) * prodAt v (J.map code) * contribution K x (J.map code) t := by
  obtain ⟨L,p,sub,mem⟩ := prescribed ord ok vj ne le
  refine le_trans ?_ (Nat.mul_le_mul_left _ (one_item K x t p mem))
  have e := clear_scale K dvd (L.map code) (codes (fun b hb => vj b (p.mem_iff.mp hb)))
  rw [List.length_map,p.length_eq,prod_perm K.shape (p.map code)] at e
  rw [← e,factor v p sub]
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (raise v x K.groups up _)))) ?_
  dsimp only [charge,item]
  exact le_of_eq (by ring)

#print axioms integer_bound
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
