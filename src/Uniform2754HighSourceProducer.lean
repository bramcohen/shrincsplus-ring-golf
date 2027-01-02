import Uniform2754HighSourceOwners
import Uniform2754HighSourceLength
import Alias29CoverSteps
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
section
section
variable {n i h : ℕ} {xs : List (Cover.Mark (Fin n))} {w : Path} {p : Tapes (Fin n)}

def laterStops (p : Tapes (Fin n)) (i : ℕ) (xs : List (Cover.Mark (Fin n))) (a : Fin n) :
    List Stop :=
  if returns xs a then [⟨i+1+10,p.pos a (i+1+10),none,i+1+10⟩] else []

def shape (k : Fin 3) (w : Path) (i : ℕ) (xs : List (Cover.Mark (Fin n))) (b : Bucket n) :=
  ∀ z ∈ xs, matchesAt k w i z (b z.key)

theorem stopsOK (e : Cover.Complete (siblingFrame w i) p (i+1) h xs) (hh : h≤11)
    (last : i+h≤46) (a : Fin n) :
    legal (i+1+(heads xs a).i) (laterStops p i xs a) := by
  by_cases r : returns xs a
  · obtain ⟨earlier,l,_,_⟩ := returnInfo e hh a r
    simp [legal,laterStops,r,Stop.valid]
    omega
  simp [legal,laterStops,r]

theorem stopCost (p : Tapes (Fin n)) (i : ℕ) (xs : List (Cover.Mark (Fin n))) (a : Fin n) :
    chainPrice (i+1+(heads xs a).i) (laterStops p i xs a) =
      if returns xs a then 1/(2:ℚ)^(10-(heads xs a).i) else 1 := by
  by_cases r : returns xs a
  · simp [laterStops,r,chainPrice,Stop.price];omega
  simp [laterStops,r,chainPrice]

theorem shapeIff (k : Fin 3) (b : Bucket n)
    (e : Cover.Complete (siblingFrame w i) p (i+1) h xs) (hh : h≤11) :
    shape k w i xs b ↔
      (∀ a ∈ owners xs, matchesAt k w i (heads xs a) (b a)) ∧
      ∀ a ∈ owners xs, meetsStops k (laterStops p i xs a) (b a) := by
  constructor
  · intro cover
    constructor
    · intro a ha
      obtain ⟨m,l,_⟩ := headSpec a ha
      have u := cover _ m
      rw [l] at u
      exact u
    intro a ha
    by_cases r : returns xs a
    · rw [laterStops,if_pos r]
      obtain ⟨z,m,key,q⟩ := r
      have t := cover _ m
      have v := (Cover.Band.Trail.after _ e _ m).1.2.2.2
      have site := samePoint t v
      rcases atMostTwo e hh a ha z m key with eq|⟨_,late,_⟩
      · rw [eq] at q;omega
      rw [key,late] at site
      simp [meetsStops,site]
    simp [laterStops,r,meetsStops]
  rintro ⟨first,next⟩ z m
  have a := owns m
  rcases atMostTwo e hh z.key a z m rfl with eq|⟨r,late,_⟩
  · have b := first z.key a
    rw [←eq] at b
    exact b
  have q := next z.key a
  rw [laterStops,if_pos r] at q
  have site := (q _ List.mem_cons_self).1
  have v := (Cover.Band.Trail.after _ e _ m).1.2.2.2
  unfold matchesAt
  rw [late,site]
  rw [late] at v
  exact v
#print axioms shapeIff
end

variable {k : Fin 3} {n i m h : ℕ} {x : Ticket} {H : Fin n → Ticket → Prop}
    {rates : Fin n → ℚ} {A : Bucket n → Prop} {xs : List (Cover.Mark (Fin n))} {p : Tapes (Fin n)}

def returnPrice (xs : List (Cover.Mark (Fin n))) :=
  ∏ a ∈ owners xs, if returns xs a then 1/(2:ℚ)^(10-(heads xs a).i) else 1

theorem shortPrice (e : Cover.Complete (firstFrame k x i) p (i+1) h xs)
    (hh : h≤11) (short : h≤10 ∨ xs.length≤11) : returnPrice xs=1 := by
  apply prod_eq_one
  intro a _
  by_cases t : returns xs a
  · obtain ⟨_,u,v,_⟩ := returnInfo e hh a t
    omega
  exact if_neg t

theorem shapePrice (v : Description k n i m x H rates (owners xs) A)
    (e : Cover.Complete (firstFrame k x i) p (i+1) h xs)
    (hh : h≤11) (last : i+h≤46)
    (z : ∀ a ∈ owners xs, v.z a=heads xs a)
    (exposed : ∀ a ∈ owners xs, Exposed k (i+1+(heads xs a).i) (H a)) :
    probability (fun b : Bucket n => A b ∧ shape k (Event.path k x) i xs b) ≤
      probability (history H) * sizeFactor m *
      (∏ a ∈ owners xs, rates a * (degreeScale k.val (i+1)/2048)) * returnPrice xs := by
  have ok (a : Fin n) (ha : a∈owners xs) :
      legal (i+1+(v.z a).i) (laterStops p i xs a) := by
    rw [z a ha]
    exact stopsOK (w:=Event.path k x) (i:=i) e hh last a
  have bound := descriptionContinued v (laterStops p i xs)
    (fun a ha => by rw [z a ha];exact exposed a ha) ok
  have eq : (∏ a ∈ owners xs, chainPrice (i+1+(v.z a).i) (laterStops p i xs a)) =
      returnPrice xs := by
    apply prod_congr rfl
    intro a ha
    rw [z a ha,stopCost]
  rw [eq] at bound
  refine le_trans ?_ bound
  apply probMono
  exact fun b g => ⟨g.1,((shapeIff (w:=Event.path k x) (i:=i) k b e hh).mp g.2).2⟩

theorem physicalShapes (k : Fin 3) (n i h : ℕ) (x : Ticket) (a : Bucket n)
    (actual : whole i h k n a x) (hh : h≤11) :
    ∃ xs, Cover.Complete (firstFrame k x i) (Event.tapes k a) (i+1) h xs ∧
      3≤xs.length ∧ shape k (Event.path k x) i xs a := by
  obtain ⟨ys,e,length,_⟩ := chooseWhole k actual hh
  refine ⟨ys,e,length,?_⟩
  intro z m
  exact (Cover.Band.Trail.after _ e _ m).1.2.2.2
#print axioms shapePrice
#print axioms physicalShapes
end

section
variable (k : Fin 3) (n i h : ℕ) (hh : h≤11)

def selected (hh : h≤11) (x : Ticket) (b : Bucket n) : List (Cover.Mark (Fin n)) :=
  if e : whole i h k n b x then (physicalShapes k n i h x b e hh).choose else []

def menu (hh : h≤11) (x : Ticket) :=
  (univ.filter (fun b : Bucket n => whole i h k n b x)).image (selected k n i h hh x)

theorem menuValid (hh : h≤11) (x : Ticket) (xs : List (Cover.Mark (Fin n)))
    (m : xs ∈ menu k n i h hh x) :
    3≤xs.length ∧ xs.length≤n+2 ∧ (repeatedSet xs).card≤2 ∧
      xs.length=(owners xs).card+(repeatedSet xs).card ∧
      ∃ b : Bucket n, whole i h k n b x ∧
        Cover.Complete (firstFrame k x i) (Event.tapes k b) (i+1) h xs := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp m
  have e := (mem_filter.mp hb).2
  rw [selected,dif_pos e]
  obtain ⟨p,l,_⟩ := (physicalShapes k n i h x b e hh).choose_spec
  exact ⟨l,atMostLoad p hh,returnCount p hh,census p hh,⟨b,e,p⟩⟩

theorem inMenu (hh : h≤11) (x : Ticket) (b : Bucket n) (e : whole i h k n b x) :
    ∃ xs ∈ menu k n i h hh x, shape k (Event.path k x) i xs b := by
  refine ⟨_,mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩,?_⟩
  rw [selected,dif_pos e]
  exact (physicalShapes k n i h x b e hh).choose_spec.2.2

theorem priceMenu (hh : h≤11) (K : Occurrence)
    (cost : Ticket → List (Cover.Mark (Fin n)) → ℚ)
    (each : ∀ x xs, xs ∈ menu k n i h hh x →
      probability (fun b => K k n b x ∧ shape k (Event.path k x) i xs b) ≤ cost x xs) :
    occurrenceCost (retain (whole i h) K) k n ≤
      Load.unitCap k * avg (fun x => ∑ xs ∈ menu k n i h hh x, cost x xs) := by
  refine casesCost k n _ _ (fun x xs b => K k n b x ∧ shape k (Event.path k x) i xs b) _ ?_ each
  intro x b e
  obtain ⟨xs,m,g⟩ := inMenu k n i h hh x b e.1
  exact ⟨xs,m,e.2,g⟩
#print axioms priceMenu
end

section
variable {n t h : ℕ} {xs : List (Cover.Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)}

def keys {m : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin m)) : List (Fin n) :=
  if e : S.card=m then
    List.ofFn (fun i => ((S.equivFinOfCardEq e).symm (σ i)).val)
  else []

theorem encodeKeys {m : ℕ} (L : List (Fin n)) (S : Finset (Fin n)) (len : m=L.length)
    (cover : ∀ a, a ∈ L ↔ a ∈ S) (size : S.card=L.length) :
    ∃ σ : Equiv.Perm (Fin m), keys S σ=L := by
  subst m
  let u : Fin L.length → S := fun j => ⟨L.get j,(cover _).mp (List.get_mem _ j)⟩
  have onto : Function.Surjective u := by
    intro a
    obtain ⟨i,e⟩ := List.mem_iff_get.mp ((cover _).mpr a.2)
    exact ⟨i,Subtype.ext e⟩
  let v := Equiv.ofBijective u ((Fintype.bijective_iff_surjective_and_card u).mpr
    ⟨onto,by simp [size]⟩)
  let c := S.equivFinOfCardEq size
  refine ⟨v.trans c,?_⟩
  rw [keys,dif_pos size]
  refine Eq.trans ?_ (List.ofFn_get L)
  apply congrArg List.ofFn
  funext j
  change (c.symm (c (u j))).val=L.get j
  rw [Equiv.symm_apply_apply]

theorem uniqueMarks {ys : List (Cover.Mark (Fin n))}
    (shape : xs.map Cover.forget=ys.map Cover.forget)
    (key : xs.map Cover.Mark.key=ys.map Cover.Mark.key) : xs=ys := by
  induction xs generalizing ys with
  | nil => simpa using shape.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at key
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at shape key
      have t := ih shape.2 key.2
      cases x;cases y
      simp [Cover.forget] at shape key
      simp_all

theorem menuCode (e : Cover.Complete f p t h xs) (hh : h≤11)
    (short : h≤10 ∨ xs.length≤11) :
    xs.map Cover.forget ∈ Cover.routes h (min h (xs.length-1)) xs.length (-1) 0 ∧
    owners xs ∈ (univ : Finset (Fin n)).powersetCard xs.length ∧
    ∃ σ : Equiv.Perm (Fin xs.length), keys (owners xs) σ=xs.map Cover.Mark.key := by
  have empty : repeatedSet xs=∅ := by
    apply eq_empty_of_forall_notMem
    intro a q
    obtain ⟨_,z,d,_⟩ := returnInfo e hh a (mem_filter.mp q).2
    omega
  have size : (owners xs).card=xs.length := by
    have q := census e hh
    rw [empty,card_empty,add_zero] at q
    exact q.symm
  refine ⟨Cover.enumerated e hh,mem_powersetCard.mpr ⟨subset_univ _,size⟩,?_⟩
  exact encodeKeys (xs.map Cover.Mark.key) (owners xs) (by simp)
    (fun a => by simp [owners]) (by simp [size])
#print axioms menuCode
end

variable (k : Fin 3) {n i h m : ℕ} (x : Ticket)
def realization (i h : ℕ) (b : Bucket n) (xs : List (Cover.Mark (Fin n))) :=
  Cover.Complete (firstFrame k x i) (Event.tapes k b) (i+1) h xs

def shapeEvent (i h : ℕ) (A : Bucket n → Prop) (g : List Cover.Tile) (b : Bucket n) :=
  A b ∧ ∃ xs, realization k x i h b xs ∧ xs.map Cover.forget=g

theorem fixedCode (Q : ℚ) (nonneg : 0≤Q) (A : Bucket n → Prop) (g : List Cover.Tile)
    (rate : Fin n → ℚ) (hh : h≤11) (short : h≤10 ∨ g.length≤11)
    (each : ∀ b xs, A b → realization k x i h b xs → xs.map Cover.forget=g →
      probability (fun b => A b ∧ shape k (Event.path k x) i xs b) ≤
        Q * ∏ a ∈ owners xs, rate a)
    (pos : ∀ a, 0≤rate a) :
    probability (shapeEvent k x i h A g) ≤ Q * orderedCost univ rate g.length := by
  let B := fun S (σ : Equiv.Perm (Fin g.length)) (b : Bucket n) =>
    A b ∧ ∃ xs, realization k x i h b xs ∧ xs.map Cover.forget=g ∧
      owners xs=S ∧ keys S σ=xs.map Cover.Mark.key
  apply orderedUnion _ _ _ _ _ B
  · dsimp only [B]
    rintro b ⟨a,xs,e,rfl⟩
    have z := menuCode e hh (by simpa using short)
    obtain ⟨σ,q⟩ := z.2.2
    have u := z.2.1
    rw [List.length_map]
    exact ⟨_,u,σ,a,xs,e,rfl,rfl,q⟩
  intro S hS σ
  by_cases t : ∃ b, B S σ b
  · obtain ⟨b,a,xs,e,v,q,keysEq⟩ := t
    have bound := each b xs a e v
    rw [q] at bound
    refine le_trans ?_ bound
    apply probMono
    rintro c ⟨d,ys,f,l,_,eq⟩
    have same := uniqueMarks (v.trans l.symm) (keysEq.symm.trans eq)
    rw [same]
    exact ⟨d,fun _ hm => (Cover.Band.Trail.after _ f _ hm).1.2.2.2⟩
  have zero : probability (B S σ)=0 := by simp [probability,avg,Masks.ind,not_exists.mp t]
  rw [zero]
  exact mul_nonneg nonneg (prod_nonneg (fun a _ => pos a))

def templates (h m : ℕ) := (Cover.routes h (min h (m-1)) m (-1) 0).toFinset
def bySize (i h m : ℕ) (A : Bucket n → Prop) (b : Bucket n) :=
  A b ∧ ∃ xs, realization k x i h b xs ∧ xs.length=m

theorem bySizeBound (Q : ℚ) (nonneg : 0≤Q) (A : Bucket n → Prop)
    (rate : Fin n → ℚ) (hh : h≤11) (short : h≤10 ∨ m≤11)
    (each : ∀ b xs, A b → realization k x i h b xs → xs.length=m →
      probability (fun b => A b ∧ shape k (Event.path k x) i xs b) ≤
        Q * ∏ a ∈ owners xs, rate a)
    (pos : ∀ a, 0≤rate a) :
    probability (bySize k x i h m A) ≤
      (templates h m).card * (Q * orderedCost univ rate m) := by
  let s := (templates h m).filter (fun g => g.length=m)
  have nn : 0≤orderedCost univ rate m := by
    unfold orderedCost subsetCost
    exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => prod_nonneg (fun a _ => pos a)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show s.card ≤ (templates h m).card from card_filter_le ..))
    (mul_nonneg nonneg nn))
  rw [←nsmul_eq_mul,←sum_const]
  apply bucketUnion _ s (shapeEvent k x i h A)
  · rintro b ⟨a,xs,e,rfl⟩
    exact ⟨xs.map Cover.forget,mem_filter.mpr ⟨List.mem_toFinset.mpr (Cover.enumerated e hh),
      List.length_map _⟩,a,xs,e,rfl⟩
  intro g hg
  have len := (mem_filter.mp hg).2
  have cost := fixedCode k (i:=i) x Q nonneg A g rate hh (by omega)
    (fun b xs a e r => each b xs a e (by rw [←len,←r,List.length_map])) pos
  rw [len] at cost
  exact cost
#print axioms bySizeBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
