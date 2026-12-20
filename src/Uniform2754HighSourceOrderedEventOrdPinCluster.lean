import Uniform2754HighSourceOrderedEventOrdPinSingle

/-! Split off the singleton coefficients of independent root legs. The
remaining polynomial keeps all terms supported on two or more pins on
one leg. Dropping the exclusion between these two parts gives an upper
bound in the disjoint-union convolution order. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {α ι : Type} [DecidableEq α] {f g f' g' : PinFlow α}

def independent (w : α → ℝ) : PinFlow α := ⟨fun A => ∏ p ∈ A, w p⟩
def cluster (f : PinFlow α) : PinFlow α :=
  ⟨fun A => if A.card = 1 then 0 else f.coeff A⟩

theorem independent_add (v w : α → ℝ) :
    independent (fun p => v p + w p) = independent v * independent w := by
  ext A
  rw [mul_coeff]
  exact prod_add v w A

theorem independent_nonneg {w : α → ℝ} (hw : ∀ p, 0 ≤ w p) : 0 ≤ independent w :=
  le_def.mpr fun _ => prod_nonneg fun p _ => hw p

theorem independent_mono {v w : α → ℝ} (hv : ∀ p, 0 ≤ v p) (hle : ∀ p, v p ≤ w p) :
    independent v ≤ independent w :=
  le_def.mpr fun _ => prod_le_prod (fun p _ => hv p) (fun p _ => hle p)

structure Peel (f g : PinFlow α) : Prop where
  unit : f.coeff ∅ = 1
  nn : 0 ≤ f
  rest : 0 ≤ g
  empty : g.coeff ∅ = 1
  single : ∀ p, g.coeff {p} = 0
  bound : f ≤ g * independent (fun p => f.coeff {p})

theorem peel_cluster (hu : f.coeff ∅ = 1) (hn : 0 ≤ f) : Peel f (cluster f) := by
  have hg : 0 ≤ cluster f := le_def.mpr fun A => by
    change 0 ≤ if A.card = 1 then 0 else f.coeff A
    split
    · exact le_rfl
    · exact coeff_nonneg hn A
  have he : (cluster f).coeff ∅ = 1 := by simp [cluster,hu]
  refine ⟨hu,hn,hg,he,fun p => by simp [cluster],le_def.mpr fun A => ?_⟩
  rw [mul_coeff]
  have hz := independent_nonneg (fun p => coeff_nonneg hn {p})
  have ht (B : Finset α) (_ : B ∈ A.powerset) :=
    mul_nonneg (coeff_nonneg hg B) (coeff_nonneg hz (A \ B))
  by_cases ha : A.card = 1
  · refine le_trans ?_ (single_le_sum ht (empty_mem_powerset A))
    obtain ⟨p,rfl⟩ := card_eq_one.mp ha
    simp [he,independent]
  · refine le_trans ?_ (single_le_sum ht (mem_powerset.mpr (Subset.refl A)))
    simp [independent,cluster,ha]

theorem Peel.mul (a : Peel f g) (b : Peel f' g') : Peel (f*f') (g*g') := by
  refine ⟨by rw [mul_coeff_empty,a.unit,b.unit,one_mul],mul_nonneg a.nn b.nn,
    mul_nonneg a.rest b.rest,by rw [mul_coeff_empty,a.empty,b.empty,one_mul],?_,?_⟩
  · intro p
    rw [single_mul a.empty b.empty,a.single,b.single,zero_add]
  · simp only [single_mul a.unit b.unit,independent_add]
    exact (mul_le_mul a.bound b.bound b.nn (a.nn.trans a.bound)).trans_eq (mul_mul_mul_comm _ _ _ _)

theorem peel_prod (S : Finset ι) (F G : ι → PinFlow α) (h : ∀ i ∈ S, Peel (F i) (G i)) :
    Peel (∏ i ∈ S, F i) (∏ i ∈ S, G i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty]
    have he : cluster (1 : PinFlow α) = 1 := by
      ext A
      by_cases ha : A = ∅
      · simp [ha,cluster,one_coeff]
      · simp [cluster,one_coeff,ha]
    simpa only [he] using (peel_cluster (f:=(1 : PinFlow α)) (by simp [one_coeff]) zero_le_one)
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

#print axioms peel_prod
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
