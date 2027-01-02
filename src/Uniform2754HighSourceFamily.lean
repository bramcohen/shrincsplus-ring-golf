import Uniform2754HighSourceProducer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
section
section
section
open Contacts Batch Finset Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
theorem constantPrice (n m : ℕ) (c : ℚ) :
    orderedCost (univ : Finset (Fin n)) (fun _ => c) m = n.descFactorial m * c^m := by
  have w (S : Finset (Fin n)) (h : S ∈ (univ : Finset (Fin n)).powersetCard m) :
      ∏ _ ∈ S, c = c^m := by rw [prod_const,(mem_powersetCard.mp h).2]
  rw [orderedCost,subsetCost,sum_congr rfl w,sum_const,nsmul_eq_mul,card_powersetCard,
    card_univ,Fintype.card_fin,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_assoc]

variable (k : Fin 3) (n h m : ℕ)

theorem firstCase (x : Ticket) (hh : h≤11) (short : h≤10 ∨ m≤11) :
    probability (bySize k x 0 h m (fun a : Bucket n => directMiss k a x)) ≤
      (templates h m).card *
        (probability (fun a : Bucket (n-m) => directMiss k a x) *
          (n.descFactorial m * (1/2048:ℚ)^m)) := by
  rw [←constantPrice]
  apply bySizeBound k x _ (probNN _) _ _ hh short _ (fun _ => by norm_num)
  intro b xs _ e len
  have card : (owners xs).card=m := by
    have g := menuCode e hh (by omega)
    exact (mem_powersetCard.mp g.2.1).2.trans len
  let P := fun a => matchesAt k (Event.path k x) 0 (heads xs a)
  have cost (a : Fin n) (ha : a∈owners xs) : probability (P a) ≤ 1/2048 := by
    have g := (Cover.Band.Trail.after _ e _ (headSpec a ha).1).1
    have t : (heads xs a).i<h := g.1
    exact firstMarker k x _ g.2.1 g.2.2.1 (by omega)
  have q := firstAssignment k (owners xs) x P cost
  rw [card,mul_comm] at q
  rw [prod_const,card]
  refine le_trans ?_ q
  apply probMono
  intro z hit
  exact ⟨hit.1,((shapeIff (w:=Event.path k x) (i:=0) k z e hh).mp hit.2).1⟩

def firstBySize (h m : ℕ) : Occurrence := fun k n b x =>
  deepAt 0 k n b x ∧ ∃ xs, realization k x 0 h b xs ∧ xs.length=m

theorem firstGeometry (hh : h≤11) (short : h≤10 ∨ m≤11) :
    occurrenceCost (firstBySize h m) k n ≤ Load.unitCap k *
      ((templates h m).card * (initialRate topHist 8 (Event.width k) (n-m) 0 1 *
        (n.descFactorial m * (1/2048:ℚ)^m))) := by
  have eq : initialRate topHist 8 (Event.width k) (n-m) 0 1 =
      avg (fun x => probability (fun a : Bucket (n-m) => directMiss k a x)) := by
    rw [←orderedEq]
    simp [ordered,marked,weight,probability]
  rw [targetCost,eq]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  rw [mul_comm (avg _),←avgTimes,←avgTimes]
  apply avgMono
  intro x
  rw [mul_comm _ (probability _)]
  refine le_trans ?_ (firstCase k n h m x hh short)
  apply probMono
  exact fun b z => ⟨z.1.2.2.1,z.2⟩
#print axioms firstGeometry
end

open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n : ℕ}

def names (xs : List (Cover.Mark (Fin n))) := (xs.map Cover.Mark.key).reverse.dedup.reverse
def links (xs : List (Cover.Mark (Fin n))) :=
  (xs.map Cover.Mark.key).map (fun a => (names xs).idxOf a)

theorem nameMembership (xs : List (Cover.Mark (Fin n))) (a : Fin n) :
    a ∈ names xs ↔ a ∈ owners xs := by simp [names,owners]

theorem nameLength (xs : List (Cover.Mark (Fin n))) :
    (owners xs).card = (names xs).length := by
  have eq : (names xs).toFinset=owners xs := by ext a;exact List.mem_toFinset.trans (nameMembership xs a)
  rw [←eq]
  exact List.toFinset_card_of_nodup (by simp [names,List.nodup_dedup])

theorem nameKeys (xs : List (Cover.Mark (Fin n))) {j : ℕ} (count : (owners xs).card=j) :
    ∃ σ : Equiv.Perm (Fin j), keys (owners xs) σ=names xs :=
  encodeKeys (names xs) (owners xs) (count.symm.trans (nameLength xs)) (nameMembership xs)
    (nameLength xs)

theorem decodeLinks (xs : List (Cover.Mark (Fin n))) :
    (links xs).map (fun i => (names xs)[i]?) = (xs.map Cover.Mark.key).map some := by
  rw [links,List.map_map]
  apply List.map_congr_left
  intro a h
  exact List.getElem?_idxOf (by simp [names,h])

theorem recover {xs ys : List (Cover.Mark (Fin n))}
    (g : xs.map Cover.forget=ys.map Cover.forget)
    (p : links xs=links ys) (labels : names xs=names ys) : xs=ys := by
  apply uniqueMarks g
  apply List.map_injective_iff.mpr (show Function.Injective (@some (Fin n)) from fun _ _ e => Option.some.inj e)
  rw [←decodeLinks,←decodeLinks,p,labels]

def extraBits (xs : List (Cover.Mark (Fin n))) :=
  ∑ a ∈ repeatedSet xs, (10-(heads xs a).i)

theorem bitsLimit {xs : List (Cover.Mark (Fin n))} {t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)}
    (e : Cover.Complete f p t h xs) (hh : h≤11) : extraBits xs ≤20 := by
  have u := returnCount e hh
  unfold extraBits
  refine le_trans (sum_le_sum (fun a (_ : a ∈ repeatedSet xs) => Nat.sub_le 10 (heads xs a).i)) ?_
  rw [sum_const,smul_eq_mul]
  omega

theorem bitsPrice (xs : List (Cover.Mark (Fin n))) :
    returnPrice xs=(1/2:ℚ)^extraBits xs := by
  rw [returnPrice,extraBits,←prod_pow_eq_pow_sum,repeatedSet,prod_filter]
  simp only [div_pow,one_pow]
#print axioms recover
#print axioms bitsPrice
end

open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
structure Pattern where
  route : List Cover.Tile
  order : List ℕ
  degree : ℕ
  bits : ℕ
  deriving DecidableEq

variable {n : ℕ}
def code (xs : List (Cover.Mark (Fin n))) : Pattern :=
  ⟨xs.map Cover.forget,links xs,(owners xs).card,extraBits xs⟩

variable (k : Fin 3) (x : Ticket) {i h : ℕ}

def fitsPattern (i : ℕ) (s : Finset (List (Cover.Mark (Fin n)))) (A : Bucket n → Prop)
    (u : Pattern) (b : Bucket n) :=
  A b ∧ ∃ xs ∈ s, code xs=u ∧ shape k (Event.path k x) i xs b

theorem patternPrice (i : ℕ) (s : Finset (List (Cover.Mark (Fin n)))) (A : Bucket n → Prop)
    (u : Pattern) (rate : Fin n → ℚ) (mass : ℚ) (pos : ∀ a, 0≤rate a) (nn : 0 ≤ mass)
    (each : ∀ xs ∈ s, code xs=u →
      probability (fun b => A b ∧ shape k (Event.path k x) i xs b) ≤
        mass * (∏ a ∈ owners xs, rate a) * returnPrice xs) :
    probability (fitsPattern k x i s A u) ≤
      mass * (1/2:ℚ)^u.bits * orderedCost univ rate u.degree := by
  let B := fun S (σ : Equiv.Perm (Fin u.degree)) (b : Bucket n) =>
    A b ∧ ∃ xs ∈ s, code xs=u ∧ owners xs=S ∧ keys S σ=names xs ∧ shape k (Event.path k x) i xs b
  apply orderedUnion _ _ _ _ _ B
  · rintro b ⟨a,xs,m,q,d⟩
    have t : (owners xs).card=u.degree := congrArg Pattern.degree q
    obtain ⟨σ,w⟩ := nameKeys xs t
    exact ⟨_,mem_powersetCard.mpr ⟨subset_univ _,t⟩,σ,a,xs,m,q,rfl,w,d⟩
  intro S _ σ
  by_cases t : ∃ b, B S σ b
  · obtain ⟨_,_,xs,m,q,r,v,_⟩ := t
    have w := each xs m q
    have bits : extraBits xs=u.bits := congrArg Pattern.bits q
    rw [r,bitsPrice,bits,mul_right_comm] at w
    refine le_trans ?_ w
    apply probMono
    rintro b ⟨a,ys,_,q',_,v',hit⟩
    have same := q.trans q'.symm
    have eq : xs=ys := recover (congrArg Pattern.route same) (congrArg Pattern.order same)
      (v.symm.trans v')
    rw [eq]
    exact ⟨a,hit⟩
  have zero : probability (B S σ)=0 := by simp [probability,avg,Masks.ind,not_exists.mp t]
  rw [zero]
  exact mul_nonneg (mul_nonneg nn (by positivity)) (prod_nonneg (fun a _ => pos a))

theorem patternMenu (hh : h≤11) (i : ℕ) (A : Bucket n → Prop)
    (rate : Pattern → Fin n → ℚ) (mass : Pattern → ℚ)
    (pos : ∀ u a, 0≤rate u a) (nn : ∀ u, 0 ≤ mass u)
    (each : ∀ xs ∈ menu k n i h hh x,
      probability (fun b => A b ∧ shape k (Event.path k x) i xs b) ≤
        mass (code xs) * (∏ a ∈ owners xs, rate (code xs) a) * returnPrice xs) :
    probability (fun b => whole i h k n b x ∧ A b) ≤
      ∑ u ∈ (menu k n i h hh x).image code,
        mass u * (1/2:ℚ)^u.bits * orderedCost univ (rate u) u.degree := by
  apply bucketUnion _ _ (fitsPattern k x i (menu k n i h hh x) A)
  · intro b e
    obtain ⟨xs,m,z⟩ := inMenu k n i h hh x b e.1
    exact ⟨_,mem_image_of_mem _ m,e.2,xs,m,rfl,z⟩
  intro u _
  apply patternPrice k x _ _ _ _ _ _ (pos u) (nn u)
  rintro xs m rfl
  exact each xs m
#print axioms patternMenu
end

section
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
variable {k : Fin 3} {n i h : ℕ} {x : Ticket} {H : Fin n → Ticket → Prop}

theorem replayShape {a b : Bucket n} {xs : List (Cover.Mark (Fin n))}
    (e : realization k x i h a xs) (g : shape k (Event.path k x) i xs b) :
    realization k x i h b xs := by
  let D := Cover.profile (firstFrame k x i) (Event.tapes k a) (i+1) h
  let F := Cover.profile (firstFrame k x i) (Event.tapes k b) (i+1) h
  suffices u : ∀ {l r : ℤ} {ys : List (Cover.Mark (Fin n))},
      D.Trail 0 (size h) l r ys → shape k (Event.path k x) i ys b →
      F.Trail 0 (size h) l r ys by exact u e g
  intro l r ys t w
  induction t with
  | done => exact .done
  | @take l r m tail hit grow rest ih =>
    have u := hit.1
    have v : F.allowed m :=
      ⟨u.1,u.2.1,u.2.2.1,w m List.mem_cons_self⟩
    exact .take ⟨v,hit.2⟩ grow (ih fun z hz => w z (List.mem_cons_of_mem _ hz))

structure Incoming (k : Fin 3) (n i : ℕ) (x : Ticket) (H : Fin n → Ticket → Prop) where
  U : Finset (Fin n)
  C : Finset (Fin n)
  r : Fin n → ℕ
  d : Fin n → ℤ
  inner : Fin n
  separate : Disjoint C U
  exposed : ∀ a, Exposed k (i+1) (H a)
  untouched : ∀ a ∈ U, H a = (fun y => Event.owner k y≠Event.owner k x)
  center : ∀ a ∈ C, ∀ y, H a y → (Event.path k y).site (i+1)=(Event.path k x).site (i+1)
  stay : ∀ a ∈ C, ∀ t, i+1≤t → t≤44 → stableUntil k (i+1) t (H a)
  valid : ∀ a ∉ U ∪ C, 1≤r a ∧ r a ≤ i+1 ∧ -4≤d a ∧ d a≤4
  site : ∀ a ∉ U ∪ C, ∀ y, H a y →
    (releaseFrame (Event.path k x) i (r a)).atSite 0 ((Event.path k y).site (r a)) (d a)
  unique : ∀ a ∉ U ∪ C, r a=i+1 → d a=1 → a=inner
  stable : ∀ a ∉ U ∪ C, ∀ t, i+1≤t → t≤44 → stableUntil k (r a) t (H a)

def Incoming.rate (v : Incoming k n i x H) := baseRate i v.U v.C v.r v.d

theorem Incoming.pos (v : Incoming k n i x H) (a : Fin n) : 0 ≤ v.rate a := by
  unfold rate baseRate
  split_ifs <;> positivity

theorem Incoming.describe (v : Incoming k n i x H) (hh : h≤11) (last : i+h≤44)
    {xs : List (Cover.Mark (Fin n))} {b : Bucket n}
    (e : realization k x i h b xs) (incoming : history H b) :
    ∃ w : Description k n i xs.length x H v.rate (owners xs)
        (fun a => history H a ∧ shape k (Event.path k x) i xs a),
      ∀ a ∈ owners xs, w.z a=heads xs a := by
  let T := owners xs
  let R := T \ (v.U ∪ v.C)
  let U := T ∩ v.U
  let C := T ∩ v.C
  have split : owners xs=R ∪ U ∪ C := by
    ext a
    simp only [T,R,U,C,mem_union,mem_sdiff,mem_inter]
    tauto
  have mem (a : Fin n) (ha : a∈R ∪ U ∪ C) : a∈owners xs := split.symm ▸ ha
  have bounds (a : Fin n) (ha : a∈owners xs) : i+1+(heads xs a).i≤44 := by
    have q : (heads xs a).i<h := (Cover.Band.Trail.after _ e _ (headSpec a ha).1).1.1
    omega
  have left : Disjoint U R := by
    rw [disjoint_left]
    exact fun a ha hr => (mem_sdiff.mp hr).2 (mem_union_left _ (mem_inter.mp ha).2)
  have right : Disjoint C (R ∪ U) := by
    rw [disjoint_left]
    intro a ha m
    rcases mem_union.mp m with hr|hu
    · exact (mem_sdiff.mp hr).2 (mem_union_right _ (mem_inter.mp ha).2)
    exact disjoint_left.mp v.separate (mem_inter.mp ha).2 (mem_inter.mp hu).2
  have paid (a : Fin n) (ha : a∈owners xs) : baseRate i U C v.r v.d a ≤ v.rate a := by
    simp [baseRate,rate,U,C,T,ha]
  have covered (a : Bucket n) (q : history H a ∧ shape k (Event.path k x) i xs a) :
      history H a ∧ ∀ z ∈ owners xs, matchesAt k (Event.path k x) i (heads xs z) (a z) :=
    ⟨q.1,((shapeIff (w:=Event.path k x) (i:=i) k a e hh).mp q.2).1⟩
  refine ⟨⟨R,U,C,heads xs,v.r,v.d,v.inner,h,Event.tapes k b,xs,rfl,e,hh,split,left,right,
    fun a ha => ⟨(headSpec a (mem a ha)).1,(headSpec a (mem a ha)).2.1⟩,
    fun a ha => bounds a (mem a ha),
    fun a ha => v.valid a (mem_sdiff.mp ha).2,
    fun a ha => v.site a (mem_sdiff.mp ha).2 (b a) (incoming a),
    fun a ha => v.unique a (mem_sdiff.mp ha).2,
    fun a ha => v.stable a (mem_sdiff.mp ha).2 _ (by omega) (bounds a (mem_sdiff.mp ha).1),
    fun a ha => v.untouched a (mem_inter.mp ha).2,
    fun a ha => v.center a (mem_inter.mp ha).2,
    fun a ha => v.stay a (mem_inter.mp ha).2 _ (by omega) (bounds a (mem_inter.mp ha).1),
    covered,paid⟩,fun _ _ => rfl⟩
#print axioms Incoming.describe
end

open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {k : Fin 3} {n i h : ℕ} {x : Ticket} {H : Fin n → Ticket → Prop}
def Incoming.fee (v : Incoming k n i x H) (a : Fin n) :=
  v.rate a * (degreeScale k.val (i+1)/2048)

theorem Incoming.nn (v : Incoming k n i x H) (a : Fin n) : 0 ≤ v.fee a := by
  have g : 0 ≤ degreeScale k.val (i+1) := le_trans (by norm_num : (0:ℚ)≤1) (le_max_left ..)
  exact mul_nonneg (v.pos _) (by positivity)

theorem Incoming.individual (v : Incoming k n i x H) (hh : h≤11) (last : i+h≤44)
    (xs : List (Cover.Mark (Fin n))) (m : xs ∈ menu k n i h hh x) :
    probability (fun b => history H b ∧ shape k (Event.path k x) i xs b) ≤
      probability (history H) * sizeFactor xs.length *
      (∏ a ∈ owners xs, v.fee a) * returnPrice xs := by
  obtain ⟨_,_,_,_,b,_,w⟩ := menuValid k n i h hh x xs m
  let A := fun b => history H b ∧ shape k (Event.path k x) i xs b
  by_cases event : ∃ a, A a
  · obtain ⟨a,u,g⟩ := event
    have e := replayShape (k:=k) (x:=x) (i:=i) (h:=h) (a:=b) w g
    obtain ⟨y,z⟩ := v.describe hh last e u
    have bound := shapePrice y e hh (by omega) z
      (fun a _ => (v.exposed a).later (by omega))
    exact le_trans (probMono (fun _ t => ⟨t,t.2⟩)) bound
  have zero : probability A=0 := by simp [probability,avg,Masks.ind,not_exists.mp event]
  change probability A ≤ _
  rw [zero,bitsPrice]
  have sf : 0 ≤ sizeFactor xs.length := by unfold sizeFactor;split <;> norm_num
  exact mul_nonneg (mul_nonneg (mul_nonneg (probNN _) sf)
    (prod_nonneg fun a _ => v.nn a)) (by positivity)

def Incoming.bill (v : Incoming k n i x H) (hh : h≤11) :=
  ∑ u ∈ (menu k n i h hh x).image code, probability (history H) * sizeFactor u.route.length *
    (1/2:ℚ)^u.bits * orderedCost univ v.fee u.degree

theorem Incoming.complete (v : Incoming k n i x H) (hh : h≤11) (last : i+h≤44) :
    probability (fun b => whole i h k n b x ∧ history H b) ≤ v.bill hh := by
  refine patternMenu k x hh i (history H) (fun _ => v.fee)
    (fun u => probability (history H) * sizeFactor u.route.length) (fun _ => v.nn) ?_ ?_
  · intro u
    apply mul_nonneg (probNN _)
    unfold sizeFactor;split <;> norm_num
  intro xs m
  simpa only [code,List.length_map] using v.individual hh last xs m

theorem historyFamily (k : Fin 3) (n i h : ℕ) (hh : h≤11) (last : i+h≤44) (K : Occurrence)
    {α : Type} (sets : Ticket → Finset α)
    (F : Ticket → α → Fin n → Ticket → Prop)
    (v : ∀ x a, Incoming k n i x (F x a))
    (cover : ∀ x b, retain (whole i h) K k n b x →
      ∃ a ∈ sets x, history (F x a) b) :
    occurrenceCost (retain (whole i h) K) k n ≤
      Load.unitCap k * avg (fun x => ∑ a ∈ sets x, (v x a).bill hh) := by
  apply casesCost k n _ _ (fun x a b => whole i h k n b x ∧ history (F x a) b)
  · intro x b t
    obtain ⟨a,m,z⟩ := cover x b t
    exact ⟨a,m,t.1,z⟩
  exact fun x a _ => (v x a).complete hh last
#print axioms historyFamily
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
