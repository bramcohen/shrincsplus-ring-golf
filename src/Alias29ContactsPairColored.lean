import Alias29ContactsPairPick
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10800
variable {I H : Type} (c : I → Bool) (p : Pick H)
def colored (e : I ↪ H) := ∀ i, p (e i)=some (c i)
abbrev Stripes := ∀ a : Bool, {i // c i=a} ↪ {j // p j=some a}

def splitColor (e : {e : I ↪ H // colored c p e}) : Stripes c p :=
  fun a => ⟨fun i => ⟨e.val i.val,by rw [e.property,i.property]⟩,
    fun _ _ h => Subtype.ext (e.val.injective (congrArg Subtype.val h))⟩

def stackColor (f : Stripes c p) : {e : I ↪ H // colored c p e} := by
  let g := fun i => (f (c i) ⟨i,rfl⟩).val
  have eq : ∀ i, p (g i)=some (c i) := fun i => (f (c i) ⟨i,rfl⟩).property
  have ev (a : Bool) (i : I) (h : c i=a) : g i=(f a ⟨i,h⟩).val := by subst a;rfl
  refine ⟨⟨g,?_⟩,eq⟩
  intro i j h
  have u := Option.some.inj ((eq i).symm.trans ((congrArg p h).trans (eq j)))
  rw [ev _ _ u,ev _ j rfl] at h
  exact congrArg Subtype.val ((f (c j)).injective (Subtype.ext h))

def stripeEquiv : {e : I ↪ H // colored c p e} ≃ Stripes c p where
  toFun := splitColor c p
  invFun := stackColor c p
  left_inv := by intro e;apply Subtype.ext;ext i;rfl
  right_inv := by
    intro f
    funext a
    apply Function.Embedding.ext
    rintro ⟨i,rfl⟩
    rfl

variable [Fintype H] [Fintype I] [DecidableEq I]
def demand (a : Bool) := (univ.filter fun i => c i=a).card

theorem stripeCount :
    (univ.filter (colored c p)).card = ∏ a : Bool,(load p a).descFactorial (demand c a) := by
  rw [←Fintype.card_subtype,Fintype.card_congr (stripeEquiv c p)]
  unfold Stripes
  rw [Fintype.card_pi]
  apply prod_congr rfl
  intro a _
  rw [Fintype.card_embedding_eq,Fintype.card_subtype,Fintype.card_subtype]
  rfl
#print axioms stripeCount
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
