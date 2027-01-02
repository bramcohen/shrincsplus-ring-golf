import Alias29ContactsPairPick
import Alias29ContactsPairDigits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10800
section
open Contacts Paths Finset
open scoped Classical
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

open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
section
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status}
  {u b : ℕ} {p : Pick H} {m : Mask} (f : Fin 4 → Bool) (v : Bool) (t : Quad) (X : ℚ)

def side (i : Fin 4) := decide (2 ≤ i.val)
def hue (y : ↥m × Bool) := side y.1.val

theorem stripeReserved : ∀ (i : Fin 4) (o a : Bool), ∀ r ∈ Choice.reserved i.val o a,
    band .pending r = some (side i) := by decide

theorem validOff (h : weight g u b p ≠ 0) (j : H) (l : (g j).live=true) : p j=none := by
  cases e : p j
  · rfl
  apply False.elim;apply h
  apply prod_eq_zero (mem_univ j)
  simp [e,sideRate,l]

theorem singleOff {s : Status} (h : s.live≠true) (o : Option Bool) (r : Role) :
    single u b f r s o v t X = single u b f r .pending o v t X := by
  cases s with
  | centered => contradiction
  | pending => rfl
  | released a i rad mark =>
    cases r with
    | none => rfl
    | some x => rcases x with ⟨k,w⟩; rfl

theorem badStripe (s : Status) (a : Option Bool) (i : Fin 4) (o : Bool) (h : a ≠ some (side i)) :
    single u b f (some (i,o)) s a v t X = 0 := by
  by_cases l : s.live=true
  · apply sum_eq_zero; intro k _;have y := k.isLt;simp [offers,l] at y
  rw [singleOff f v t X l]
  apply sum_eq_zero
  intro k _
  have e := List.get_mem (offers .pending u b f (some (i,o))) k
  generalize (offers .pending u b f (some (i,o))).get k = r at *
  simp only [offers,Status.live,Bool.false_eq_true,false_or] at e
  split at e
  · contradiction
  have eq := stripeReserved i o (f i) r e
  simp [slice,raw,eq,h]

theorem uncolored (e : Labeling m H) (h : ¬colored (hue (m:=m)) p e) :
    (∏ j, single u b f (role e j) (g j) (p j) v t X) = 0 := by
  unfold colored at h
  push Not at h
  obtain ⟨y,hy⟩ := h
  apply prod_eq_zero (mem_univ (e y))
  rw [roleAt]
  exact badStripe f v t X _ _ _ _ hy

theorem absentSize (p : Pick H) :
    absent p = Fintype.card H - load p false - load p true := by
  have h := card_filter_add_card_filter_not (s:=univ) (fun j => p j=some false)
  have k := card_filter_add_card_filter_not (s:=univ.filter fun j => p j ≠some false)
    (fun j => p j=some true)
  rw [filter_filter,filter_filter] at k
  have a : univ.filter (fun j => p j ≠some false ∧ p j=some true) = univ.filter (fun j => p j=some true) := by
    ext j;simp only [mem_filter,mem_univ,true_and];cases p j with
    | none => simp
    | some x => cases x <;> simp
  have b : univ.filter (fun j => p j ≠some false ∧ ¬p j=some true) = univ.filter (fun j => p j=none) := by
    ext j;simp only [mem_filter,mem_univ,true_and];cases p j with
    | none => simp
    | some x => cases x <;> simp
  rw [a,b] at k
  rw [card_univ] at h
  unfold absent load
  rw [←h,←k];omega
#print axioms uncolored
end

variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status}
  {u b : ℕ} {p : Pick H} {m : Mask} {w : Window} (f : Fin 4 → Bool) (v : Bool) (t : Quad) (X : ℚ)

def stripeProduct (u b q k : ℕ) (n : Bool → ℕ) (m : Mask)
    (f : Fin 4 → Bool) (v : Bool) (t : Quad) (X : ℚ) :=
  single u b f none .centered none v t X ^ k *
  single u b f none .pending none v t X ^ (q-n false-n true-k) *
  (∏ a, single u b f none .pending (some a) v t X ^ room (hue (m:=m)) n a) *
  ∏ y : ↥m × Bool, single u b f (some (y.1.val,y.2)) .pending (some (hue y)) v t X

theorem validProduct (h : weight g u b p ≠ 0) (r : Fits b g w) (e : Labeling m H)
    (c : colored hue p e) : (∏ j, single u b f (role e j) (g j) (p j) v t X) =
      stripeProduct u b (Fintype.card H) w.k (load p) m f v t X := by
  let S := atAge b g 0
  have eq (j : H) : j∈S ↔ (g j).live=true := by simp [S,atAge,(legalAge (r.reach.1 j)).1]
  have dis : ∀ j∈S, p j=none := fun j hj => validOff h j ((eq j).mp hj)
  rw [←prod_sdiff (subset_univ (univ.image e)),prod_image e.injective.injOn,stripeProduct,
    ←r.k,←absentSize]
  congr 1
  · apply freeRoom c S dis
    intro j hj
    have ne : ¬∃ y, e y=j := by simpa using (mem_sdiff.mp hj).2
    rw [role,dif_neg ne]
    split
    · rename_i hj
      rw [dis j hj]
      have l := (eq j).mp hj
      cases a : g j <;> simp [a,Status.live] at l ⊢
    rename_i hj
    rw [singleOff f v t X (mt (eq j).mpr hj)]
    cases p j <;> rfl
  apply prod_congr rfl
  intro y _
  have h0 : (g (e y)).live ≠ true := by
    intro z
    have t := validOff h _ z
    rw [c y] at t
    contradiction
  rw [roleAt,c y,singleOff f v t X h0]

def tallyProduct (u b q k : ℕ) (n : Bool → ℕ) (m : Mask)
    (f : Fin 4 → Bool) (v : Bool) (t : Quad) (X : ℚ) :=
  ((∏ a, (n a).descFactorial (demand (hue (m:=m)) a):ℕ):ℚ) *
      stripeProduct u b q k n m f v t X

theorem allLabels (h : weight g u b p ≠ 0) (r : Fits b g w) (m : Mask) :
    (∑ e : Labeling m H, ∏ j, single u b f (role e j) (g j) (p j) v t X) =
      tallyProduct u b (Fintype.card H) w.k (load p) m f v t X := by
  rw [tallyProduct,←stripeCount,←nsmul_eq_mul,←sum_const, sum_filter]
  apply sum_congr rfl
  intro e _
  split
  · exact validProduct f v t X h r e ‹_›
  exact uncolored f v t X e ‹_›
#print axioms allLabels
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
