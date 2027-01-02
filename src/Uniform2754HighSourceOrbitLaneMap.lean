import Uniform2754HighSourceOrbitValidate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Rolling
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option linter.constructorNameAsVariable false

section
open _root_.Alias29.Digest (Ticket)
section
open Finset Contacts Batch Twin
set_option maxHeartbeats 2600000
set_option maxRecDepth 19000
section
set_option maxHeartbeats 3000000
section
set_option maxHeartbeats 2900000
section
set_option maxHeartbeats 2300000
section
set_option maxHeartbeats 3200000
variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket) (hn : 3≤n) (hi : i<44)
    {J : Type} [Fintype J] (W : J → LateBook k i y n) (early : i<8)

def witness := ∀ x s b v z,0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z →
  ∃ (j : J) (a d : ℕ),a+d≤(W j).u.total ∧
    ∃ o : Owners (tight s (firstFrame k y i) k (i+1)) (W j).u.lag,
      contacts o x ∧ supplied o ((W j).C a d s (layout o.labels))
        (signedRoutes k i y hi (W j) x v z a d s (layout o.labels)) (orbitLeftover b) 1

theorem fromWitness (live : witness k i y hn hi W) : lateSupply k i y hn hi W early := by
  intro x s b v z h
  obtain ⟨j,a,d,r,o,c,p⟩ := live x s b v z h
  let e := layout o.labels
  let costs : J → Parts := fun l A D E => Masks.ind (l=j ∧ A=a ∧ D=d ∧ E=e)
  refine ⟨costs,?_,?_⟩
  · have upper : detached k i hn hi y s (fixedCut k i hi y s) x b v z ≤ 1 := by
      unfold detached Masks.ind
      dsimp only
      split_ifs <;> norm_num
    refine upper.trans ?_
    unfold partialSum
    refine le_trans ?_ (single_le_sum (fun l _ => sum_nonneg fun A _ =>
      sum_nonneg fun D _ => sum_nonneg fun E _ => indPos _) (mem_univ j))
    refine le_trans ?_ (single_le_sum (fun A _ => sum_nonneg fun D _ =>
      sum_nonneg fun E _ => indPos _) (mem_range.mpr (by omega : a<(W j).u.total+1)))
    refine le_trans ?_ (single_le_sum (fun D _ => sum_nonneg fun E _ =>
      indPos _) (mem_range.mpr (by omega : d<(W j).u.total-a+1)))
    refine le_trans ?_ (single_le_sum (fun E _ => indPos _)
      (List.mem_toFinset.mpr (arrange o.labels).1))
    simp [costs,Masks.ind,e]
  intro l A D _ E _ pos
  have eq : l=j ∧ A=a ∧ D=d ∧ E=e := by
    by_contra m
    simp [costs,Masks.ind,m] at pos
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  refine ⟨o,rfl,c,?_⟩
  simpa only [costs,Masks.ind,if_true,and_self] using p
end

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
end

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
end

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
end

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
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
