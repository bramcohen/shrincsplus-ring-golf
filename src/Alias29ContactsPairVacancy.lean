import Alias29ContactsPairPick
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10800
section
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

variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq H]
  {c : I → Bool} {p : Pick H} {e : I ↪ H}

def absent (p : Pick H) := (univ.filter fun j => p j=none).card

theorem vacancy (h : colored c p e) (a : Option Bool) :
    ((univ \ (univ.image e)).filter (fun j => p j=a)).card =
      (univ.filter fun j => p j=a).card - (univ.filter fun i => some (c i)=a).card := by
  let S := univ.filter fun i => some (c i)=a
  let T := univ.filter fun j => p j=a
  have sub : S.image e ⊆ T := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _,(h i).trans (mem_filter.mp hi).2⟩
  have eq : (univ \ univ.image e).filter (fun j => p j=a) = T \ S.image e := by
    ext j
    simp only [S,T,mem_sdiff,mem_univ,mem_image,mem_filter,true_and]
    constructor
    · rintro ⟨n,l⟩
      exact ⟨l,fun ⟨i,_,k⟩ => n ⟨i,k⟩⟩
    rintro ⟨l,n⟩
    exact ⟨fun ⟨i,k⟩ => n ⟨i,by rw [←h i,k,l],k⟩,l⟩
  rw [eq,card_sdiff_of_subset sub,card_image_of_injective _ e.injective]

def room (c : I → Bool) (n : Bool → ℕ) (a : Bool) := n a - demand c a

theorem freeRoom (h : colored c p e) (S : Finset H) (dis : ∀ j ∈ S, p j=none)
    (F : H → ℚ) (A D : ℚ) (V : Bool → ℚ)
    (v : ∀ j ∈ univ \ (univ.image e), F j =
      if j ∈ S then A else match p j with | none => D | some a => V a) :
    (∏ j ∈ univ \ (univ.image e), F j) =
      A^S.card * D^(absent p-S.card) * ∏ a, V a ^ room c (load p) a := by
  let J := univ \ (univ.image e)
  have sub : S ⊆ J := by
    intro j hj
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rintro he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    have err := (h i).symm.trans (dis _ hj); contradiction
  have sub0 : S ⊆ J.filter (fun j => p j=none) :=
    fun j hj => mem_filter.mpr ⟨sub hj,dis j hj⟩
  have eq (j : H) (hj : j ∈ J) : F j =
      (if j ∈ S then A else 1) * (if j ∈ J.filter (fun j => p j=none) \ S then D else 1) *
        ∏ a, (if p j=some a then V a else 1) := by
    rw [v j hj,Fintype.prod_bool]
    by_cases k : j ∈ S
    · simp [k,dis j k]
    cases e : p j with
    | none => simp [k,e,hj]
    | some a => cases a <;> simp [k,e,hj]
  have v1 (a : Bool) : (J.filter fun j => p j=some a).card = room c (load p) a := by
    rw [vacancy h]
    simp [room,demand,load]
  have v0 : (J.filter fun j => p j=none).card = absent p := by rw [vacancy h];simp [absent]
  rw [prod_congr rfl eq,prod_mul_distrib,prod_mul_distrib,←prod_filter,←prod_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    inter_eq_right.mpr (sdiff_subset.trans (filter_subset ..)),prod_const,prod_const,
    card_sdiff_of_subset sub0,v0,prod_comm]
  simp only [←prod_filter,prod_const,v1]
#print axioms freeRoom
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
