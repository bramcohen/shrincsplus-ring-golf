import Uniform2752InteriorJointMarginal

/-! JointHistogram2752. Compatible helper orders have a six-factor count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
variable {K L : Type} {q : ℕ}

abbrev Fibre (f : K → Fin 6) (d : Fin 6) := {i // f i = d}
abbrev MatchesBy (f : K → Fin 6) (g : L → Fin 6) :=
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

theorem familyCard [Fintype K] [Fintype L] (f : K → Fin 6) (g : L → Fin 6) :
    Fintype.card (MatchesBy f g) = ∏ d, ways (Fintype.card (Fibre f d))
      (Fintype.card (Fibre g d)) := by
  simp only [MatchesBy,Fintype.card_pi,waysCard]

def assembleBy {f : K → Fin 6} {g : L → Fin 6} (v : MatchesBy f g) : K ≃ L :=
  ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight v)).trans
    (Equiv.sigmaFiberEquiv g)

theorem preserves {f : K → Fin 6} {g : L → Fin 6} (v : MatchesBy f g) (i : K) :
    g (assembleBy v i) = f i := (v (f i) ⟨i,rfl⟩).property

theorem assembleInj {f : K → Fin 6} {g : L → Fin 6} :
    Function.Injective (assembleBy (f := f) (g := g)) := by
  intro v w eq
  funext d
  apply Equiv.ext
  rintro ⟨i,rfl⟩
  exact Subtype.ext (DFunLike.congr_fun eq i)

def restrictBy {f : K → Fin 6} {g : L → Fin 6} (e : K ≃ L)
    (same : ∀ i, g (e i) = f i) : MatchesBy f g := fun d =>
  { toFun := fun i => ⟨e i.val,(same i.val).trans i.property⟩
    invFun := fun j => ⟨e.symm j.val,by rw [← same,e.apply_symm_apply]; exact j.property⟩
    left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
    right_inv := fun _ => Subtype.ext (e.apply_symm_apply _) }

theorem assembleRestrict {f : K → Fin 6} {g : L → Fin 6} (e : K ≃ L)
    (same : ∀ i, g (e i) = f i) :
    assembleBy (restrictBy e same) = e := by
  apply Equiv.ext
  intro i
  rfl

def histogram (E : Finset (Fin q)) (p : Fin q → Fin 6) (o : Offsets) : ℚ :=
  (↑(∏ d : Fin 6, ways (Fintype.card (Fibre o.2 d))
      (Fintype.card (Fibre (fun x : E => p x.val) d))) : ℚ) / E.card.factorial

abbrev Orders (E : Finset (Fin q)) (p : Fin q → Fin 6) (o : Offsets) :=
  MatchesBy o.2 (fun x : E => p x.val)

def tupleOf (E : Finset (Fin q)) (p : Fin q → Fin 6) (o : Offsets) (v : Orders E p o) :
    InjTuple 4 (Fin q) :=
  ⟨o.1,⟨fun i => (assembleBy v i).val,fun _ _ h => (assembleBy v).injective (Subtype.ext h)⟩⟩

theorem tupleInj (E : Finset (Fin q)) (p : Fin q → Fin 6) (o : Offsets) :
    Function.Injective (tupleOf E p o) := by
  intro v w eq
  apply assembleInj
  simp only [tupleOf,Sigma.mk.injEq,heq_eq_eq,true_and] at eq
  refine Equiv.ext fun i => Subtype.ext ?_
  exact congrArg (fun h => h.val i) eq

theorem tuplePrice (E : Finset (Fin q)) (p : Fin q → Fin 6) (o : Offsets) (v : Orders E p o) :
    (if offsetWord p (tupleOf E p o v) = o then orderMass E (tupleOf E p o v) else 0) =
      1 / (E.card.factorial : ℚ) := by
  have eq : offsetWord p (tupleOf E p o v) = o := by
    obtain ⟨i,f⟩ := o
    exact congrArg (Sigma.mk i) (funext fun j => preserves v j)
  have len : o.1.val = E.card := by simpa using Fintype.card_congr (assembleBy v)
  rw [if_pos eq,orderMass,if_pos ⟨len,fun i => (assembleBy v i).property⟩]

theorem tupleCover (E : Finset (Fin q)) (p : Fin q → Fin 6) (o : Offsets)
    (x : InjTuple 4 (Fin q)) (eq : offsetWord p x = o) (nz : orderMass E x ≠ 0) :
    x ∈ univ.image (tupleOf E p o) := by
  subst o
  unfold orderMass at nz
  split at nz
  · rename_i h
    let lift : Fin x.1.val → E := fun i => ⟨x.2.1 i,h.2 i⟩
    have bij : Function.Bijective lift :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ he => x.2.2 (congrArg Subtype.val he),by simp [h.1]⟩
    let e := Equiv.ofBijective lift bij
    have same : ∀ i, p (e i).val = (offsetWord p x).2 i := fun _ => rfl
    let v : Orders E p (offsetWord p x) := restrictBy e same
    exact mem_image.mpr ⟨v,mem_univ _,rfl⟩
  · exact (nz rfl).elim

theorem offsetExact (E : Finset (Fin q)) (p : Fin q → Fin 6) (o : Offsets) :
    (∑ x : InjTuple 4 (Fin q), if offsetWord p x = o then orderMass E x else 0) =
      histogram E p o := by
  let fee := fun x : InjTuple 4 (Fin q) => if offsetWord p x = o then orderMass E x else 0
  calc
    _ = ∑ x ∈ univ.image (tupleOf E p o), fee x := by
      symm
      apply sum_subset (subset_univ _)
      intro x _ miss
      unfold fee
      split
      · rename_i eq
        by_contra nz
        exact miss (tupleCover E p o x eq nz)
      · rfl
    _ = ∑ v, fee (tupleOf E p o v) := sum_image (tupleInj E p o).injOn
    _ = _ := by
      simp only [fee,tuplePrice,sum_const,card_univ,nsmul_eq_mul,Orders,familyCard,histogram]
      ring

theorem pairHistogram (S : Source k q) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (a : Bucket q) (r : Ticket) :
    pairDraw S.family c u z a r =
      if matchBase S c u z a r then
        (∑ x, (S.family.data a r).g1 x) *
        (∏ i, ∑ x, (S.family.data a r).g2 i x) *
        histogram (guardMin (Event.terminal k ∘ a) (Event.terminal k r)
          (centersAt k a r 44).toList) (offsets k a r) z.2
      else 0 := by
  rw [pairMarginal,← offsetExact]
  rfl

#print axioms familyCard
#print axioms preserves
#print axioms assembleInj
#print axioms assembleRestrict
#print axioms tupleInj
#print axioms tuplePrice
#print axioms tupleCover
#print axioms offsetExact
#print axioms pairHistogram
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
