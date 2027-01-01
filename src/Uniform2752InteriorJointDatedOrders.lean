import Mathlib

/-! JointDatedOrders2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival.DatedOrders
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K L : Type}

abbrev Fibre (f : K → Fin 4) (d : Fin 4) := {i // f i = d}
abbrev MatchesBy (f : K → Fin 4) (g : L → Fin 4) :=
  ∀ d, Fibre f d ≃ Fibre g d

def ways (a b : ℕ) := if a = b then a.factorial else 0

private theorem waysCard (X Y : Type) [Fintype X] [Fintype Y] :
    Fintype.card (X ≃ Y) = ways (Fintype.card X) (Fintype.card Y) := by
  unfold ways
  split
  · rename_i e
    exact Fintype.card_equiv (Fintype.equivOfCardEq e)
  · rename_i ne
    letI : IsEmpty (X ≃ Y) := ⟨fun e => ne (Fintype.card_congr e)⟩
    simp

theorem familyCard [Fintype K] [Fintype L] (f : K → Fin 4) (g : L → Fin 4) :
    Fintype.card (MatchesBy f g) = ∏ d, ways (Fintype.card (Fibre f d))
      (Fintype.card (Fibre g d)) := by
  simp only [MatchesBy,Fintype.card_pi]
  exact Finset.prod_congr rfl fun d _ => by convert waysCard (Fibre f d) (Fibre g d)

def assembleBy {f : K → Fin 4} {g : L → Fin 4} (v : MatchesBy f g) : K ≃ L :=
  ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight v)).trans
    (Equiv.sigmaFiberEquiv g)

theorem preserves {f : K → Fin 4} {g : L → Fin 4} (v : MatchesBy f g) (i : K) :
    g (assembleBy v i) = f i := (v (f i) ⟨i,rfl⟩).property

theorem assembleInj {f : K → Fin 4} {g : L → Fin 4} :
    Function.Injective (assembleBy (f := f) (g := g)) := by
  intro v w eq
  funext d
  apply Equiv.ext
  rintro ⟨i,rfl⟩
  exact Subtype.ext (DFunLike.congr_fun eq i)

def restrictBy {f : K → Fin 4} {g : L → Fin 4} (e : K ≃ L)
    (same : ∀ i, g (e i) = f i) : MatchesBy f g := fun d =>
  { toFun := fun i => ⟨e i.val,(same i.val).trans i.property⟩
    invFun := fun j => ⟨e.symm j.val,by rw [← same,e.apply_symm_apply]; exact j.property⟩
    left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
    right_inv := fun _ => Subtype.ext (e.apply_symm_apply _) }

theorem assembleRestrict {f : K → Fin 4} {g : L → Fin 4} (e : K ≃ L)
    (same : ∀ i, g (e i) = f i) :
    assembleBy (restrictBy e same) = e := by
  apply Equiv.ext
  intro i
  rfl


abbrev Alloc (g : L → Fin 4) (K : Type) := Σ d : K → Fin 4, MatchesBy d g

def merge (g : L → Fin 4) (a : Alloc g K) : K ≃ L := assembleBy a.2

theorem mergeBij (g : L → Fin 4) : Function.Bijective (merge (K := K) g) := by
  constructor
  · rintro ⟨d,v⟩ ⟨e,w⟩ eq
    change assembleBy v = assembleBy w at eq
    have de : d = e := by
      funext i
      rw [← preserves v i,← preserves w i,eq]
    subst e
    exact congrArg (Sigma.mk d) (assembleInj eq)
  intro e
  let d := fun i => g (e i)
  exact ⟨⟨d,restrictBy e (fun _ => rfl)⟩,assembleRestrict (f := d) (g := g) e (fun _ => rfl)⟩

variable [Fintype K] [Fintype L]

theorem orderSum (g : L → Fin 4) (F : (K ≃ L) → ℚ) :
    ∑ e, F e = ∑ d : K → Fin 4, ∑ v : MatchesBy d g, F (assembleBy v) := by
  calc
    _ = ∑ u : Alloc g K, F (merge g u) :=
      (Fintype.sum_bijective (merge g) (mergeBij g) (fun u => F (merge g u)) F (fun _ => rfl)).symm
    _ = _ := by rw [Fintype.sum_sigma] <;> rfl

def correct (d : K → Fin 4) (g : L → Fin 4) :=
  ∀ i, Fintype.card (Fibre d i) = Fintype.card (Fibre g i)

def multiplicity (g : L → Fin 4) := ∏ i, (Fintype.card (Fibre g i)).factorial

theorem allocations (d : K → Fin 4) (g : L → Fin 4) :
    Fintype.card (MatchesBy d g) = if correct d g then multiplicity g else 0 := by
  rw [familyCard]
  split
  · rename_i hit
    exact prod_congr rfl fun i _ => by simp [ways,hit i]
  · rename_i miss
    obtain ⟨i,hi⟩ := not_forall.mp miss
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem dateSum (g : L → Fin 4) (F : (K → Fin 4) → ℚ) :
    (∑ e : K ≃ L, F (fun i => g (e i))) =
      (∑ d : K → Fin 4, if correct d g then F d else 0) * multiplicity g := by
  rw [orderSum g,sum_mul]
  apply sum_congr rfl
  intro d _
  have e (v : MatchesBy d g) : (fun i => g (assembleBy v i)) = d := funext (preserves v)
  simp only [e,sum_const,card_univ,nsmul_eq_mul,allocations]
  split <;> simp [mul_comm]

#print axioms familyCard
#print axioms preserves
#print axioms assembleInj
#print axioms assembleRestrict
#print axioms mergeBij
#print axioms orderSum
#print axioms allocations
#print axioms dateSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival.DatedOrders
