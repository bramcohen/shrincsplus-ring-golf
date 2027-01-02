import Uniform2752InteriorBandLongPick

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset Profile
open Uniform2752InteriorBandSieveBinsRef (keyIn maxGap)
open scoped Classical
noncomputable section
set_option autoImplicit false


abbrev GroupKey := ℕ × ℕ × ℕ

def groupOf (i : ℕ) (R : Finset Arc) : GroupKey := (R.card+i,endsOf R,col R)

def longRate (i : ℕ) (f : GroupKey → ℕ → ℚ) : ByAge i :=
  fun R g => Family.premium R * f (groupOf i R) ((missing R).card - min 128 (∑ j, span (g j)))

def longBill (i : ℕ) (f : GroupKey → ℕ → ℚ) (k : GroupKey) :=
  ∑ l ∈ range (maxGap k.1 k.2.1 + 1), (row i k.1 k.2.1 l k.2.2 : ℚ) / 91 * f k l

theorem long_mass (d : Menu) (i : ℕ) (f : GroupKey → ℕ → ℚ) (T : Finset GroupKey)
    (valid : ∀ S ∈ d.sets, Valid S)
    (into : ∀ R ∈ (d.picks i).image restOf, groupOf i R ∈ T)
    (key : ∀ k ∈ T, i ≤ k.1 ∧ keyIn k.1 k.2.1 = true)
    (pos : ∀ k ∈ T, ∀ l, 0 ≤ f k l)
    (stop : ∀ k ∈ T, ∀ l, maxGap k.1 k.2.1 < l → f k l = 0) :
    mass d i (longRate i f) ≤ ∑ k ∈ T, longBill i f k := by
  let A := (d.picks i).image restOf
  have ok (R : Finset Arc) (hr : R ∈ A) : Valid R ∧ i ≤ (missing R).card := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    have h := remains (d.valid hp).2 (valid _ (d.valid hp).1)
    exact ⟨h.valid,h.enough⟩
  rw [show mass d i (longRate i f) = ∑ R ∈ A, bins
    (fun w => Family.premium R * f (groupOf i R) ((missing R).card-w)) i 0 from
    mass_gap d i (fun R w => Family.premium R * f (groupOf i R) ((missing R).card-w)),
    ← sum_fiberwise_of_maps_to into]
  refine sum_le_sum fun k hk => ?_
  let B := A.filter fun R => groupOf i R = k
  refine le_trans ?_ (paid_lows i k.1 k.2.1 k.2.2 (key k hk).1 (key k hk).2 B
    (fun R hr => (ok R (mem_filter.mp hr).1).1) ?_
    (fun R hr => (ok R (mem_filter.mp hr).1).2) (f k) (pos k hk) (stop k hk))
  · refine le_of_eq (sum_congr rfl fun R hr => ?_)
    rw [(mem_filter.mp hr).2]
  intro R hr
  have e := (mem_filter.mp hr).2
  rw [← e]
  exact ⟨(Nat.add_sub_cancel _ _).symm,rfl,rfl,rfl⟩

def domain (q i : ℕ) : Finset GroupKey :=
  (Icc i q ×ˢ range 3 ×ˢ range 21).filter fun k => keyIn k.1 k.2.1 = true

theorem key_ok {q i : ℕ} {k : GroupKey} (hk : k ∈ domain q i) :
    i ≤ k.1 ∧ keyIn k.1 k.2.1 = true :=
  ⟨(mem_Icc.mp (mem_product.mp (mem_filter.mp hk).1).1).1,(mem_filter.mp hk).2⟩

theorem group_eq {i : ℕ} {R S : Finset Arc} (r : Remains i S R) :
    groupOf i R = (S.card,endsOf S,col S) := by
  rw [groupOf,r.size,r.edge,r.column]

theorem group_mem {i q : ℕ} {R S : Finset Arc} (r : Remains i S R)
    (v : Valid S) (size : S.card ≤ q) (skip : ¬ (S.card = 3 ∧ (missing S).card = 0)) :
    groupOf i R ∈ domain q i ∧
    (missing S).card ≤ maxGap (groupOf i R).1 (groupOf i R).2.1 := by
  rw [group_eq r]
  obtain ⟨key,gap⟩ := key_range (gap_mem v skip)
  have two : endsOf S < 3 := by
    unfold endsOf Uniform2752InteriorBandSieveBinsRef.eta
    split_ifs <;> decide
  have le : i ≤ S.card := by have := r.size; omega
  exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨le,size⟩,
    mem_product.mpr ⟨mem_range.mpr two,mem_range.mpr (col_bound v.1 v.2.1)⟩⟩,key⟩,gap⟩

end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
