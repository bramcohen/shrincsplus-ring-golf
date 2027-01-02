import Uniform2754HighSourceOrbitWitness
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 3500000
set_option maxRecDepth 19000
section
section
section
section
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
section
section
variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44)
    {J : Type} [Fintype J] (W : ∀ y,J → LateBook k i y n)

theorem doubledQuote {h : ℕ} (hh : h≤11) (lo : 2≤h) (early : i<8)
    (live : ∀ y,witness k i y hn hi (W y))
    (U : J → Joint.Query) (L : J → List Rolling.Step) (H c : J → ℕ)
    (sameU : ∀ y j,(W y j).u=U j)
    (sameC : ∀ y j,(W y j).c=c j)
    (sameG : ∀ y j,(W y j).grid=dualGrid (L j) (H j) (c j))
    (ok : ∀ j,(U j).grant.ok)
    (p : J → ℕ → ℚ) (ceil : ∀ j f,avg (fun y => quote k i y n (c j) f) ≤ p j f) :
    occurrenceCost (selectedThree i h hh) k n ≤
      2*(Load.unitCap k * ∑ j,score (U j) (p j) (dualGrid (L j) (H j) (c j))) := by
  have b := Twin.dualScore k i hn hi (fun y j => latePackage k i y (W y j) early)
    hh lo early (fun y => lateAssemble k i y hn hi (W y) early
     (fromWitness k i y hn hi (W y) early (live y))) U L H c sameU sameG ok
     (fun j f => 2*p j f) (by
       intro j f
       change avg (fun y => 2*quote k i y n (W y j).c f) ≤ 2*p j f
       simp_rw [sameC,avgMultiple]
       exact mul_le_mul_of_nonneg_left (ceil j f) (by norm_num))
  refine b.trans (le_of_eq ?_)
  rw [mul_left_comm (2:ℚ)]
  apply congrArg (Load.unitCap k * ·)
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  unfold score
  rw [mul_sum]
  exact sum_congr rfl fun f _ => mul_assoc _ _ _
#print axioms doubledQuote
end

section
variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket) (hn : 3≤n) (hi : i<44)
    {J : Type} [Fintype J] (W : J → LateBook k i y n) (early : i<8)
include early in
theorem detachedHistory (s : Shape) (x : Bucket 3) (b : Bucket n) (v : Bool) (z : Ticket)
    (h : 0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z)
    (lag : ℕ) (l : lag ≤3) :
    ∃ o : Owners (base s k y i) lag, contacts o x ∧ eachVisit s k y i x lag o := by
  let V := fun j => allContacts s k y i (x j)
  have a := (detachedWitnessed k i hn hi y s (fixedCut k i hi y s) x b v z h).1
  obtain ⟨o,c,t,q⟩ := assignVisits (by omega : i+1≤43) l V x a
    (fun j => realContacts s k y i (x j))
  refine ⟨o,⟨?_,c.2⟩,?_⟩
  · intro j d r e
    have p := c.1 j
    rw [e] at p
    exact p.2
  intro j d bound hit outside
  obtain ⟨w,m,rfl⟩ := included s k y i (x j) (realSeat j) (a j) d bound hit outside
  refine ⟨t j w m,?_⟩
  intro r hr
  obtain ⟨tr,e,p⟩ := (q r).mp hr j w m
  refine ⟨tr,e,?_⟩
  intro u hu
  rw [show u=⟨i+1+w.age,by omega⟩ from Fin.ext hu]
  exact p.trans (realContacts s k y i (x j) w m).symm

include early in
theorem bookedWitness
    (assign : ∀ x s b v z,0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z →
      ∃ (j : J) (a d : ℕ),a+d≤(W j).u.total ∧ (W j).u.lag≤3 ∧
      ∀ o : Owners (base s k y i) (W j).u.lag,
        contacts o x → eachVisit s k y i x (W j).u.lag o →
        supplied o ((W j).C a d s (layout o.labels))
          (signedRoutes k i y hi (W j) x v z a d s (layout o.labels)) (orbitLeftover b) 1) :
    witness k i y hn hi W := by
  intro x s b v z h
  obtain ⟨j,a,d,r,l,p⟩ := assign x s b v z h
  obtain ⟨o,c,g⟩ := detachedHistory k i y hn hi early s x b v z h _ l
  exact ⟨j,a,d,r,o,c,p o c g⟩
#print axioms detachedHistory
#print axioms bookedWitness
end

variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket) (hn : 3≤n) (hi : i<44)
    {J : Type} (W : J → LateBook k i y n) (early : i<8)
    {lag : ℕ} {s : Shape} (o : Owners (base s k y i) lag) (x : Bucket 3)

def observeOnly : Owners (base s k y i) lag :=
    {o with future := fun r => r=(fun j => shown k (o.plans j) (x j))}

theorem actualOnly (g : Fin 6) (r : Fin 3 → Option Trace) (p : (observeOnly k i y o x).test g r) :
    r=(fun j => shown k (o.plans (order g j)) (x (order g j))) := by
  change r ∘ (shuffle g).symm = (fun j => shown k (o.plans j) (x j)) at p
  funext j
  have u := congrFun p (shuffle g j)
  rw [Function.comp_apply,Equiv.symm_apply_apply] at u
  exact u

include early in
theorem actualWitness
    (assign : ∀ x s b v z,0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z →
      ∃ (j : J) (a d : ℕ),a+d≤(W j).u.total ∧ (W j).u.lag≤3 ∧
      ∀ o : Owners (base s k y i) (W j).u.lag,
        contacts o x → eachVisit s k y i x (W j).u.lag o →
        ∀ g,sortedBy o.labels g →
        let C := (W j).C a d s (layout o.labels)
        ∃ l : Fin C.count,
        1 ≤ signedRoutes k i y hi (W j) x v z a d s (layout o.labels) g l (orbitLeftover b) ∧
        C.L l=o.plans ∘ order g ∧
        C.A l (fun m => shown k (o.plans (order g m)) (x (order g m)))) :
    witness k i y hn hi W := by
  intro x s b v z h
  obtain ⟨j,a,d,r,l,p⟩ := assign x s b v z h
  obtain ⟨o,c,g⟩ := detachedHistory k i y hn hi early s x b v z h _ l
  refine ⟨j,a,d,r,observeOnly k i y o x,⟨c.1,rfl⟩,?_⟩
  intro t ht
  obtain ⟨u,e,q,w⟩ := p o c g t ht
  refine ⟨u,e,(W j).init _ _ _ _,q,?_⟩
  intro z hz
  rw [actualOnly k i y o x t z hz]
  exact w
#print axioms actualWitness
end

variable {n d N : ℕ} (r : LateLine n d N) (q : Labels n → Ticket)
def accepted :=
   (∀ i,r.H i (q i)) ∧
   ∃ T ∈ r.pool.powersetCard d,∃ l : Fin d.factorial,∀ i ∈ T,
     (r.p i (q i)).site (r.plan T l i).val.t=(r.plan T l i).val.u

theorem lineNN : 0≤lateSum r.p r.H r.pool d r.plan q := by
  apply sum_nonneg
  intro T _
  apply sum_nonneg
  intro l _
  apply prod_nonneg
  intro i _
  unfold chargeLate
  split <;> exact indPos _

theorem linePays (hit : accepted r q) : 1≤lateSum r.p r.H r.pool d r.plan q := by
  obtain ⟨ok,T,h,l,slots⟩ := hit
  have pos (U : Finset (Labels n)) (a : Fin d.factorial) :
      0 ≤ ∏ i,chargeLate r.p r.H U (r.plan U a) i (q i) := by
    apply prod_nonneg
    intro i _
    unfold chargeLate
    split <;> exact indPos _
  unfold lateSum
  refine le_trans ?_ (single_le_sum (fun U _ => sum_nonneg fun a _ => pos U a) h)
  refine le_trans ?_ (single_le_sum (fun a _ => pos T a) (mem_univ l))
  apply le_of_eq
  symm
  apply prod_eq_one
  intro i _
  by_cases m : i∈T
  · simp [chargeLate,Masks.ind,m,ok i,slots i m]
  simp [chargeLate,Masks.ind,m,ok i]

variable (u : Joint.Query) (a : ℕ) (S : Split n u a d)
theorem sectionPays (D : Finset (Bucket n)) (F : Bucket n → Ticket → ℚ)
    (w : ℚ) (pos : 0≤w)
    (live : (pairDraw n q).1∈D → 0 < F (pairDraw n q).1 (pairDraw n q).2 →
      F (pairDraw n q).1 (pairDraw n q).2 ≤ w ∧ ∃ j,accepted (S.lines j) q) :
    onSection D F q ≤ w * withLate u a d S q := by
  have nn (j : Fin S.count) := lineNN (S.lines j) q
  have e : 0≤w * withLate u a d S q := mul_nonneg pos (sum_nonneg fun j _ => nn j)
  unfold onSection
  split
  next h =>
    by_cases p : 0<F (pairDraw n q).1 (pairDraw n q).2
    · obtain ⟨r,j,c⟩ := live h p
      refine r.trans (le_mul_of_one_le_right pos ?_)
      exact (linePays _ _ c).trans (single_le_sum (fun x _ => nn x) (mem_univ j))
    exact (le_of_not_gt p).trans e
  exact e
#print axioms sectionPays
end

open Finset Contacts Batch Rolling
open _root_.Alias29.Digest (Ticket)
open scoped Classical
def wholeGrant : Joint.Grant := ⟨1,0,0,0⟩
theorem wholeOK : wholeGrant.ok := by norm_num [wholeGrant,Joint.Grant.ok]

def widthRoles (a : ℕ) (e : Weights) := a+e.1+e.2.1
def laterRoles (d : ℕ) (e : Weights) := d+e.2.2
abbrev bins (H c a d : ℕ) (e : Weights) :=
    ↥(sectionOf H c (widthRoles a e) (laterRoles d e))
abbrev places (d : ℕ) (e : Weights) (x : ℕ × ℕ) :=
  (Fin e.1 ↪ Fin x.1) × (Fin e.2.1 ↪ Fin x.2) × (Fin e.2.2 ↪ Fin (laterRoles d e))
abbrev Posting (H c a d : ℕ) (e : Weights) :=
  Σ x : bins H c a d e,places d e x.val

variable (H c a d : ℕ) (e : Weights)
def landing (u : Posting H c a d e) : Census :=
    ⟨c,widthRoles a e-u.1.val.1-u.1.val.2,u.1.val.1,u.1.val.2,laterRoles d e⟩

theorem placesCount (x : ℕ × ℕ) :
    Fintype.card (places d e x)=Joint.factor x.1 x.2 e.1 e.2.1 * (laterRoles d e).descFactorial e.2.2 := by
  simp only [places,Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fin,
    Joint.factor,mul_assoc]

theorem landingTotal (L : List Rolling.Step) :
    shifted (dualGrid L H c) wholeGrant a d e =
      ∑ u : Posting H c a d e,Rolling.run L seed35 (landing H c a d e u) := by
  simp only [shifted,Joint.term,wholeGrant,one_mul,zero_mul,add_zero,dualGrid,projection]
  rw [sum_mul,Fintype.sum_sigma]
  change (∑ z ∈ sectionOf H c (widthRoles a e) (laterRoles d e), _ ) = _
  rw [←sum_attach]
  apply sum_congr rfl
  intro z _
  dsimp only [landing]
  rw [sum_const,card_univ,placesCount,nsmul_eq_mul,Nat.cast_mul]
  unfold widthRoles laterRoles
  ring

theorem landingLoad (u : Posting H c a d e) : (landing H c a d e u).load ≤ H := by
  have q := (mem_filter.mp u.1.property).2
  simp only [landing,Census.load]
  omega
#print axioms landingTotal
#print axioms landingLoad
end

open Finset Contacts Batch Rolling
open scoped Classical
section
abbrev SubsetOfSize (n i : ℕ) := ↥((univ : Finset (Fin n)).powersetCard i)
theorem subsetCount (n i : ℕ) : Fintype.card (SubsetOfSize n i)=n.choose i := by
  simp only [SubsetOfSize,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

abbrev Selection (w : Rolling.Block) (p : Census) (j r s : ℕ) :=
    SubsetOfSize p.b j × SubsetOfSize p.c r × SubsetOfSize p.d s ×
    Fin (j+(r+s)).factorial × SubsetOfSize w.departures (j+(r+s)-w.returns)
abbrev LaneTag (w : Rolling.Block) (p : Census) :=
    Σ j : Fin (p.b+1),Σ r : Fin (p.c+1),Σ s : Fin (p.d+1),Selection w p j.val r.val s.val
variable (endBlock : Bool) (w : Rolling.Block) (p z : Census)
def channel (j r s : ℕ) :=
  if Rolling.admissible w p j (r+s) ∧ Rolling.changed endBlock w p j (r+s)=z then
    (1/3:ℚ)^s * w.rank * w.marker * (1/(if endBlock then 256 else 512))^(j+(r+s)-w.returns)
  else 0

def byLabel (x : LaneTag w p) := channel endBlock w p z x.1.val x.2.1.val x.2.2.1.val

theorem channelSum (j r s : ℕ) :
    (∑ _ : Selection w p j r s,channel endBlock w p z j r s) =
    Rolling.weight p.b p.c p.d j r s * Rolling.advance endBlock w p z j (r+s) := by
  simp only [sum_const,card_univ,nsmul_eq_mul,Selection,Fintype.card_prod,subsetCount,
    Fintype.card_fin,Nat.cast_mul,channel,Rolling.weight,Rolling.advance,Rolling.localFee,Rolling.release]
  split <;> ring

theorem laneMap : (∑ x : LaneTag w p,byLabel endBlock w p z x)=Rolling.lane endBlock w p z := by
  rw [Rolling.expand]
  rw [Fintype.sum_sigma,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sigma,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_sigma,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun s _ => ?_
  exact channelSum endBlock w p z j.val r.val s.val
#print axioms channelSum
#print axioms laneMap
end

section
private theorem listIndex {X : Type} (L : List X) (f : X → ℚ) :
    (∑ i : Fin L.length,f (L.get i))=(L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    change (∑ i : Fin (L.length+1),f ((a::L).get i))=_
    rw [Fin.sum_univ_succ,List.map_cons,List.sum_cons]
    exact congrArg (f a + ·) ih

variable (S : Rolling.Step) (z : Census)
abbrev EdgeTag :=
  Σ p : ↥S.source,Σ i : Fin (S.menu p.val).length,LaneTag ((S.menu p.val).get i) p.val

def edgePrice (r : EdgeTag S) :=
    byLabel S.last ((S.menu r.1.val).get r.2.1) r.1.val z r.2.2

theorem edgeMap (T : Table) :
    (∑ r : EdgeTag S,edgePrice S z r*T r.1.val)=roll S T z := by
  unfold roll
  conv_rhs => rw [←sum_attach]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro p _
  rw [Fintype.sum_sigma]
  dsimp only [edgePrice]
  simp_rw [←sum_mul,laneMap]
  rw [mul_comm]
  exact congrArg (T p.val * ·) (listIndex (S.menu p.val) (fun w => Rolling.lane S.last w p.val z))

theorem edgePositive (r : EdgeTag S) : 0≤edgePrice S z r := by
  let w := (S.menu r.1.val).get r.2.1
  have v : w.valid := S.valid _ r.1.property w (List.get_mem _ _)
  have a : 0 ≤ w.rank := v.2.2.2.1
  have b : 0 ≤ w.marker := v.2.2.2.2
  unfold edgePrice byLabel channel
  split
  · split <;> positivity
  exact le_rfl

theorem edgeLoad (r : EdgeTag S) (h : edgePrice S z r≠0) : r.1.val.load≤z.load := by
  let w := (S.menu r.1.val).get r.2.1
  have v : w.valid := S.valid _ r.1.property w (List.get_mem _ _)
  unfold edgePrice byLabel channel at h
  split at h
  next a =>
    rw [←a.2,conservation v a.1]
    omega
  exact False.elim (h rfl)
#print axioms edgeMap
#print axioms edgePositive
#print axioms edgeLoad
end

def Trail : List Rolling.Step → Type
  | [] => Unit
  | S::L => EdgeTag S × Trail L

def trails : (L : List Rolling.Step) → Fintype (Trail L)
  | [] => inferInstanceAs (Fintype Unit)
  | S::L => letI := trails L; inferInstanceAs (Fintype (EdgeTag S × Trail L))
attribute [local instance] trails

def trailCost (T : Table) : (L : List Rolling.Step) → Census → Trail L → ℚ
  | [],z,_ => T z
  | S::L,z,r => edgePrice S z r.1 * trailCost T L r.1.1.val r.2

theorem trailSum (T : Table) (L : List Rolling.Step) (z : Census) :
    (∑ r : Trail L,trailCost T L z r)=Rolling.run L T z := by
  induction L generalizing z with
  | nil =>
    change (∑ _ : Unit,T z)=T z
    simp
  | cons S L ih =>
    change (∑ r : EdgeTag S × Trail L,
       edgePrice S z r.1*trailCost T L r.1.1.val r.2)=roll S (Rolling.run L T) z
    rw [Fintype.sum_prod_type]
    simp_rw [←mul_sum,ih]
    exact edgeMap S z (Rolling.run L T)

theorem trailPositive (T : Table) (ok : good T) (L : List Rolling.Step) (z : Census) (r : Trail L) :
    0≤trailCost T L z r := by
  induction L generalizing z with
  | nil => exact ok _
  | cons S L ih =>
    rw [trailCost]
    exact mul_nonneg (edgePositive _ _ _) (ih _ _)

#print axioms trailSum
#print axioms trailPositive
end

open Finset Contacts Batch Rolling
open scoped Classical
section
attribute [local instance] trails
variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} {e : Weights}
    (C : Choices s f k t lag e)

def accepts (j : Fin C.count) (x : Bucket 3) :=
   C.A j (fun i => Return.fresh (C.L j i) (x i))

theorem distribute {I : Type} [Fintype I] (cap : I → ℚ)
    (line : I → Fin C.count → Bucket 3 → Prop)
    (matchLine : ∀ j x,accepts C j x → ∃ u,line u j x)
    (bill : ∀ u,∑ j,C.w j*probability (line u j) ≤ cap u) :
    futureSum C ≤ ∑ u,cap u := by
  refine le_trans ?_ (sum_le_sum (s:=univ) (fun u _ => bill u))
  conv_rhs => rw [sum_comm]
  unfold futureSum
  apply sum_le_sum
  intro j _
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (C.nn j)
  unfold continuationFee probability
  rw [←avgSeries]
  apply avgMono
  intro x
  by_cases p : accepts C j x
  · obtain ⟨u,q⟩ := matchLine j x p
    have z := single_le_sum (s:=univ) (f:=fun u => Masks.ind (line u j x))
      (fun _ _ => indPos _) (mem_univ u)
    exact le_trans (le_of_eq (by unfold accepts at p;simp [Masks.ind,p,q])) z
  unfold accepts at p
  exact le_trans (le_of_eq (by simp [Masks.ind,p])) (sum_nonneg fun _ _ => indPos _)

variable (L : List Rolling.Step) (H c a d : ℕ)
abbrev Wire (e : Weights) := Posting H c a d e × Trail L
def valueWire (w : Wire L H c a d e) :=
    trailCost seed35 L (landing H c a d e w.1) w.2

theorem link
    (line : Wire L H c a d e → Fin C.count → Bucket 3 → Prop)
    (matchLine : ∀ j x,accepts C j x → ∃ u,line u j x)
    (bill : ∀ w,∑ j,C.w j*probability (line w j) ≤ valueWire L H c a d w) :
    futureSum C ≤ shifted (dualGrid L H c) wholeGrant a d e := by
  refine le_trans (distribute C _ line matchLine bill) (le_of_eq ?_)
  rw [landingTotal,Fintype.sum_prod_type]
  exact sum_congr rfl fun u _ => trailSum seed35 L (landing H c a d e u)
#print axioms link
end

def permutations (m : ℕ) : Equiv.Perm (Fin m) ≃ Fin m.factorial :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_perm,Fintype.card_fin])
def numbering {I : Type} (S : Finset I) {m : ℕ} (r : Fin m.factorial) :=
  if h : S.card=m then
    List.ofFn (fun i => ((S.equivFinOfCardEq h).symm ((permutations m).symm r i)).val)
  else []

theorem numberingAll {I : Type} [DecidableEq I] (xs : List I) (h : xs.Nodup)
    {m : ℕ} (sz : m=xs.length) :
    ∃ r : Fin m.factorial,numbering xs.toFinset r=xs := by
  subst m
  have size := List.toFinset_card_of_nodup h
  let u : Fin xs.length → ↥xs.toFinset := fun j => ⟨xs.get j,by simp⟩
  have onto : Function.Surjective u := by
    intro x
    obtain ⟨i,e⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp x.property)
    exact ⟨i,Subtype.ext e⟩
  let v := Equiv.ofBijective u ((Fintype.bijective_iff_surjective_and_card u).mpr
    ⟨onto,by rw [Fintype.card_fin,Fintype.card_coe,size]⟩)
  let c := xs.toFinset.equivFinOfCardEq size
  refine ⟨permutations xs.length (v.trans c),?_⟩
  rw [numbering,dif_pos size,Equiv.symm_apply_apply]
  refine Eq.trans ?_ (List.ofFn_get xs)
  apply congrArg List.ofFn
  funext j
  change (c.symm (c (u j))).val=xs.get j
  rw [Equiv.symm_apply_apply]

abbrev Pool (p : Census) := Fin p.b ⊕ Fin p.c ⊕ Fin p.d
variable (w : Rolling.Block) (p : Census)
def useOrder (x : LaneTag w p) : List (Pool p) :=
  let b := x.2.2.2
  numbering (b.1.val.disjSum (b.2.1.val.disjSum b.2.2.1.val)) b.2.2.2.1

theorem selectRoles (xs : List (Pool p)) (h : xs.Nodup) (D : Finset (Fin w.departures))
    (sz : D.card=xs.length-w.returns) :
    ∃ x : LaneTag w p,useOrder w p x=xs ∧ x.2.2.2.2.2.2.2.val=D := by
  let X := xs.toFinset
  let B := univ.filter (fun i : Fin p.b => Sum.inl i ∈ X)
  let C := univ.filter (fun i : Fin p.c => Sum.inr (Sum.inl i) ∈ X)
  let D' := univ.filter (fun i : Fin p.d => Sum.inr (Sum.inr i) ∈ X)
  have eq : B.disjSum (C.disjSum D')=X := by
    ext a
    rcases a with i|j|l <;> simp [B,C,D']
  have m : B.card+(C.card+D'.card)=xs.length := by
    rw [←card_disjSum,←card_disjSum,eq]
    exact List.toFinset_card_of_nodup h
  have bound {n : ℕ} (S : Finset (Fin n)) : S.card<n+1 := by
    simpa using Nat.lt_succ_of_le (card_le_univ S)
  obtain ⟨r,e⟩ := numberingAll xs h m
  refine ⟨⟨⟨B.card,bound B⟩,⟨C.card,bound C⟩,⟨D'.card,bound D'⟩,
    ⟨B,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩,
    ⟨C,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩,
    ⟨D',mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩,
    r,⟨D,mem_powersetCard.mpr ⟨subset_univ _,?_⟩⟩⟩,?_,rfl⟩
  · dsimp only
    rw [m,sz]
  dsimp only [useOrder]
  rw [eq]
  exact e
#print axioms selectRoles
end

section
open Finset Contacts Batch Rolling
open scoped Classical
section
abbrev Action := Σ p : Census,Σ w : Rolling.Block,List (Pool p) × Finset (Fin w.departures)
def oneAction (S : Rolling.Step) (x : EdgeTag S) : Action :=
  let w := (S.menu x.1.val).get x.2.1
  let r := x.2.2
  ⟨x.1.val,w,useOrder w x.1.val r,r.2.2.2.2.2.2.2.val⟩
def permitted (S : Rolling.Step) (a : Action) :=
  a.1∈S.source ∧ a.2.1∈S.menu a.1 ∧ a.2.2.1.Nodup ∧
  a.2.2.2.card=a.2.2.1.length-a.2.1.returns
theorem encodeOne (S : Rolling.Step) (a : Action) (h : permitted S a) :
    ∃ x : EdgeTag S,oneAction S x=a := by
  rcases a with ⟨p,w,xs,D⟩
  obtain ⟨m,t,n,l⟩ := h
  change w∈S.menu p at t
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp t
  obtain ⟨q,u,v⟩ := selectRoles ((S.menu p).get i) p xs n D l
  refine ⟨⟨⟨p,m⟩,i,q⟩,?_⟩
  dsimp only [oneAction]
  rw [u,v]

def itinerary : (L : List Rolling.Step) → Trail L → List Action
  | [],_ => []
  | S::L,x => oneAction S x.1 :: itinerary L x.2
theorem encodeList {L : List Rolling.Step} {as : List Action}
    (h : List.Forall₂ permitted L as) : ∃ x : Trail L,itinerary L x=as := by
  induction h with
  | nil => exact ⟨(),rfl⟩
  | cons h _ ih =>
    obtain ⟨u,rfl⟩ := encodeOne _ _ h
    obtain ⟨t,rfl⟩ := ih
    exact ⟨(u,t),rfl⟩
#print axioms encodeOne
#print axioms encodeList
end

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} {e : Weights}
    (C : Choices s f k t lag e) (L : List Rolling.Step) (H c a d : ℕ)

theorem replay
    (receipt : Posting H c a d e → List Action → Fin C.count → Bucket 3 → Prop)
    (walk : ∀ j x,accepts C j x → ∃ p xs,List.Forall₂ permitted L xs ∧ receipt p xs j x)
    (cap : ∀ p : Posting H c a d e,∀ r : Trail L,
      (∑ j,C.w j*probability (receipt p (itinerary L r) j)) ≤
        trailCost seed35 L (landing H c a d e p) r) :
    futureSum C ≤ shifted (dualGrid L H c) wholeGrant a d e := by
  apply link C L H c a d (fun w => receipt w.1 (itinerary L w.2))
  · intro j x h
    obtain ⟨p,xs,m,b⟩ := walk j x h
    obtain ⟨r,rfl⟩ := encodeList m
    exact ⟨(p,r),b⟩
  exact fun w => cap w.1 w.2
#print axioms replay
end

open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable (k : Fin 3) (y : Ticket) (n m : ℕ)
def many (b : Bucket n) := m≤(survivors (survivor k y) b).card
def centerTail (n m : ℕ) : ℚ := n.choose m * (1/2048:ℚ)^m
theorem tooMany : probability (many k y n m) ≤ centerTail n m := by
  have site : probability (survivor k y) ≤ 1/2048 :=
    earlyPoint k 8 (by fin_cases k <;> decide) (by decide) ((Event.path k y).site 8)
  let P := fun S : Finset (Fin n) => fun b : Bucket n => S ⊆ survivors (survivor k y) b
  refine le_trans (bucketUnion _ (univ.powersetCard m) P (fun _ => (1/2048:ℚ)^m) ?_ ?_) ?_
  · intro b h
    obtain ⟨S,hm⟩ := Finset.card_pos.mp (show 0 < ((survivors (survivor k y) b).powersetCard m).card by rw [card_powersetCard];exact Nat.choose_pos h)
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hm
    exact ⟨S,mem_powersetCard.mpr ⟨subset_univ _,sz⟩,sub⟩
  · intro S h
    have q := prescribed univ S (subset_univ S) (fun _ => survivor k y)
    change probability (P S)=(∏ _ ∈ S, probability (survivor k y)) at q
    rw [q,prod_const,(mem_powersetCard.mp h).2]
    exact pow_le_pow_left₀ (probNN _) site _
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]
  exact le_rfl

variable (i : ℕ) (s : Shape)
def charged (x : Bucket 3) := history (fun j => prep (base s k y i) (realSeat j)) x
theorem chargedMass : probability (charged k y i s)=prior (base s k y i) := by
  unfold charged
  rw [historyProb,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [Finset.univ_eq_empty,prod_empty,mul_one,←mul_assoc]
  rfl

def spill (x : Bucket 3) (b : Bucket n) :=
  Masks.ind (charged k y i s x)*Masks.ind (many k y (n-3) m (orbitLeftover b))
theorem spillCost (early : i<8) :
    2 * avg (fun x => avg (spill k y n m i s x)) ≤ ((1:ℚ)/2048)^3 * centerTail (n-3) m := by
  have eq (x : Bucket 3) : avg (spill k y n m i s x)=
      probability (many k y (n-3) m)*Masks.ind (charged k y i s x) := by
    unfold spill probability
    rw [avgMultiple,restAverage n (fun r => Masks.ind (many k y (n-3) m r)),mul_comm]
  simp_rw [eq,avgMultiple]
  change 2*(probability (many k y (n-3) m)*probability (charged k y i s)) ≤ _
  rw [chargedMass,mul_comm (probability _),←mul_assoc]
  have z := initialMass s k i y early
  rw [markerRate k i early] at z
  exact mul_le_mul z (tooMany k y (n-3) m) (probNN _) (by positivity)
#print axioms spillCost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
