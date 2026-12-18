import Uniform2754ChainScalarProofGroups
namespace Uniform2754.ChainScalarProof
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option exponentiation.threshold 10000

theorem permuted (f : ℕ → ℤ) :
    ∑ i ∈ range 5040,f (idx i) = ∑ i ∈ range 5040,f i := by
  have inj : Set.InjOn idx (↑(range 5040)) := by
    intro a ha b hb e
    have x : inv (idx a) = a := (perm ⟨a,mem_range.mp ha⟩).2
    have y : inv (idx b) = b := (perm ⟨b,mem_range.mp hb⟩).2
    exact x.symm.trans ((congrArg inv e).trans y)
  have eq : (range 5040).image idx = range 5040 := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (perm ⟨i,mem_range.mp hi⟩).1
    rw [card_image_of_injOn inj]
  rw [←sum_image inj,eq]

theorem part (k j i : ℕ) (hi : i < 1943) (n : ℕ) (hn : n ≤ offset (i+1)-offset i) :
    ∑ v ∈ range n, sample (idx (offset i+v)) k j =
      consume (center i) (fresh i) (offset i) n *
        ((center i ^ k * fresh i ^ j : ℕ) : ℤ) := by
  induction n with
  | zero => rw [sum_range_zero,consume,zero_mul]
  | succ n ih =>
    have h : C (idx (offset i+n)/16) (idx (offset i+n)%16) = center i ∧
        A (idx (offset i+n)/16) (idx (offset i+n)%16) = fresh i :=
      of_decide_eq_true (List.all_eq_true.mp (checks i hi).2.1 _ (List.mem_range.mpr hn))
    rw [sum_range_succ,ih (by omega)]
    simp only [consume,add_mul,sample,h.1,h.2,true_and,if_true]

theorem partial_eq (k j n : ℕ) (hn : n ≤ 1943) :
    ∑ v ∈ range (offset n), sample (idx v) k j = ∑ i ∈ range n, poly i k j := by
  induction n with
  | zero => rw [limits.1,sum_range_zero,sum_range_zero]
  | succ n ih =>
    have h := checks n hn
    have h' : offset (n+1) = offset n + (offset (n+1) - offset n) := (Nat.add_sub_of_le h.1).symm
    rw [h',sum_range_add,ih (by omega),sum_range_succ,part k j n hn _ le_rfl]
    change _ + grouped n * _ = _
    rw [h.2.2,poly]

theorem raw_eq (k j : ℕ) (h : k+j ≤ 10) :
    ∑ r ∈ range 5040, sample r k j = (packed k j : ℤ) := by
  have e := partial_eq k j 1943 le_rfl
  rw [limits.2,permuted (fun r => sample r k j),atom_eq k j h] at e
  exact e

def rawCoeff (k j i : ℕ) :=
  ((∑ r ∈ range 5040, sample r k j).toNat >>> (224*i)) % 2^224

theorem rawCoeff_eq (k j i : ℕ) (h : k+j ≤ 10) : rawCoeff k j i = coeff k j i := by
  rw [rawCoeff,raw_eq k j h,Int.toNat_natCast,coeff]

#print axioms rawCoeff_eq
end Uniform2754.ChainScalarProof
