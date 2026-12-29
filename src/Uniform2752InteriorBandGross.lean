import Uniform2752InteriorBandFanout

/-! Upper bound for one ordinary donor root, expressed in the
ten selection prices. The two singleton terms are kept separate. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
open BandSites Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev Port := Bool ⊕ Key
abbrev Prices := Fin 10 → ℚ

def kind (p : Key) : Fin 8 :=
  if p.2.val = 0 ∨ p.2.val = 2^p.1.val then ⟨7-p.1.val,by omega⟩
  else ⟨min 7 (8-p.1.val),by omega⟩

def slot : Port → Fin 10
  | .inl false => 0
  | .inl true => 1
  | .inr p => ⟨2+(kind p).val,by omega⟩

def Represents (w : Target) (t : Slot) (a : Site) : Port → Prop
  | .inl false => a.role = .direct t
  | .inl true => a.role = .outer t
  | .inr p => Shows w t a p

def factor (guard : Bool) (n : ℕ) (z : ℤ) : Port → ℚ
  | .inl false => directRate guard n
  | .inl true => outerRate guard n
  | .inr p => entry n z p

theorem nonneg (guard : Bool) (n : ℕ) (z : ℤ) (p : Port) : 0 ≤ factor guard n z p := by
  rcases p with (_|_)|p
  · simp only [factor,directRate]; split_ifs <;> norm_num
  · simp only [factor,outerRate]; split_ifs <;> norm_num
  exact entry_nonneg _ _ _

theorem represented {w : Target} {t : Slot} {a : Site} {p : Port} (h : Represents w t a p)
    (b : Site) : rate a b ≤
      factor (decide (b.role = .guard)) (b.role.date-t.val) (column w t b) p := by
  rcases p with (_|_)|p
  · simp only [Represents] at h
    simp [rate,h,factor]
  · simp only [Represents] at h
    simp [rate,h,factor]
  exact bound h b

def coeff (n : ℕ) (z : ℤ) (i : Fin 8) :=
  ∑ p : Key with kind p = i, entry n z p

def linear (A : Prices) (n : ℕ) (z : ℤ) :=
  ∑ i : Fin 8, A ⟨2+i.val,by omega⟩ * coeff n z i

def gross (A : Prices) (guard : Bool) (n : ℕ) (z : ℤ) :=
  (A 0 * directRate guard n + A 1 * outerRate guard n) + linear A n z

theorem gross_eq (A : Prices) (guard : Bool) (n : ℕ) (z : ℤ) :
    gross A guard n z = ∑ p : Port, A (slot p) * factor guard n z p := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool,add_comm (A (slot (.inl true)) * _)]
  unfold gross
  congr 1
  unfold linear
  rw [← sum_fiberwise_of_maps_to (fun p _ => mem_univ (kind p))]
  exact sum_congr rfl fun i _ => by
    rw [coeff,mul_sum]
    exact sum_congr rfl fun p hp => by simp only [slot,factor,(mem_filter.mp hp).2]

variable {ι : Type}

theorem gross_bound (w : Target) (t : Slot) (b : Site) (L : Layout ι) (S : Finset ι)
    (upper : ι → ℚ) (A : Prices) (pos : ∀ i, 0 ≤ A i)
    (p : ι → Port) (inj : Set.InjOn p S)
    (site : ∀ j ∈ S, Represents w t (L.atSite j) (p j))
    (price : ∀ j ∈ S, 0 ≤ upper j ∧ upper j ≤ A (slot (p j))) :
    ∑ j ∈ S, upper j * rate (L.atSite j) b ≤
      gross A (decide (b.role = .guard)) (b.role.date-t.val) (column w t b) := by
  rw [gross_eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (S.image p))
    (fun i _ _ => mul_nonneg (pos _) (nonneg _ _ _ i)))
  rw [sum_image inj]
  exact sum_le_sum fun j hj =>
    (mul_le_mul_of_nonneg_left (represented (site j hj) b) (price j hj).1).trans
      (mul_le_mul_of_nonneg_right (price j hj).2 (nonneg _ _ _ _))

#print axioms gross_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
