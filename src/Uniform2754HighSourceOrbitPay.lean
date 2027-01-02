import Uniform2754HighSourceOrbitLateBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000
section
section
abbrev OrderTag (n m : ℕ) := Finset (Fin n) × Fin m.factorial
abbrev Voucher (n m : ℕ) := OrderTag n m ⊕ OrderTag n m ⊕ (Fin m × OrderTag n (m-1))
variable {n m : ℕ} (k : Fin 3) (y : Ticket)
def credit (c : ℕ) (v : Permit k y n m) (b : Bucket n) (F : OrderTag n m → ℚ) (u : OrderTag n m) :=
  if u.1∈((survivors (survivor k y) b)ᶜ).powersetCard m then
    Masks.ind ((survivors (survivor k y) b).card=c)* (F u *
      ∏ j ∈ u.1,Masks.ind ((v.plan u.1 u.2 j).hit k (b j)))
  else 0

theorem creditSum (c : ℕ) (v : Permit k y n m) (b : Bucket n) (F : OrderTag n m → ℚ) :
    (∑ u,credit k y c v b F u) =
    Masks.ind ((survivors (survivor k y) b).card=c)*
      ∑ T ∈ ((survivors (survivor k y) b)ᶜ).powersetCard m,
        ∑ l : Fin m.factorial,F (T,l)* ∏ j ∈ T,Masks.ind ((v.plan T l j).hit k (b j)) := by
  rw [Fintype.sum_prod_type,mul_sum]
  let D := ((survivors (survivor k y) b)ᶜ).powersetCard m
  rw [←sum_subset (subset_univ D) (f:=fun T => ∑ l,credit k y c v b F (T,l))
    (by intro T _ h;unfold D at h;simp [credit,h])]
  apply sum_congr rfl
  intro T h
  unfold D at h
  simp only [credit,h,if_true,mul_sum]

theorem flatCredit (c : ℕ) (v : Permit k y n m) (b : Bucket n) (w : ℚ) :
    (∑ u,credit k y c v b (fun _ => w) u)=routeCost k y c m v.plan b*w := by
  rw [creditSum,routeCost]
  simp only [←mul_sum]
  ring

variable (p : Ticket → Path) (c : ℕ) (v : Allocation k y n m) (b : Bucket n) (z : Ticket)
def stamp : Voucher n m → ℚ
  | .inl u => credit k y (c-1) v.same b
      (fun _ => Masks.ind (0<c)*Masks.ind (Twin.centered p (Event.path k y) z)) u
  | .inr (.inl u) => credit k y c v.absent b
      (fun _ => Masks.ind (¬Twin.centered p (Event.path k y) z)) u
  | .inr (.inr (j,u)) => credit k y c (v.used j) b
      (fun r => Masks.ind (¬Twin.centered p (Event.path k y) z ∧
        (p z).site (v.seat j r.1 r.2).val.t=(v.seat j r.1 r.2).val.u)) u

theorem stampSum : (∑ u,stamp k y p c v b z u)=admission k y p c v b z := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [stamp]
  rw [flatCredit,flatCredit,Fintype.sum_prod_type]
  simp only [creditSum,admission,occupied]
  ring

theorem stampPos (u : Voucher n m) : 0 ≤ stamp k y p c v b z u := by
  rcases u with u|u|⟨j,u⟩ <;> simp only [stamp,credit] <;> split
  all_goals first | exact le_rfl | apply mul_nonneg (indPos _);apply mul_nonneg
  all_goals first | exact indPos _ | exact mul_nonneg (indPos _) (indPos _) |
    exact prod_nonneg fun _ _ => indPos _
#print axioms stampSum
#print axioms stampPos
end

section
variable {n m : ℕ} (k : Fin 3) (y : Ticket)
    (p : Ticket → Path) (c : ℕ) (v : Allocation k y n m)

private theorem collectLines {I A : Type} [Fintype I] [Fintype A] [DecidableEq A] (P : I → Prop)
    (code : I → A) (amount : A → ℚ)
    (nn : ∀ a,0≤amount a) (ok : ∀ i,P i → 1≤amount (code i))
    (uniq : ∀ i,P i → ∀ j,P j → code i=code j → i=j) :
    ∑ i,Masks.ind (P i) ≤ ∑ a,amount a := by
  let S := univ.filter P
  have h : Set.InjOn code S := by
    intro i hi j hj
    exact uniq i (mem_filter.mp hi).2 j (mem_filter.mp hj).2
  have t := sum_le_sum_of_subset_of_nonneg (subset_univ (S.image code))
    (f:=amount) (fun a _ _ => nn a)
  rw [sum_image h] at t
  have eq : ∑ i,Masks.ind (P i)=∑ _ ∈ S,(1:ℚ) := by simp [Masks.ind,S]
  rw [eq]
  exact le_trans (sum_le_sum fun i hi => ok i (mem_filter.mp hi).2) t

variable (u : Joint.Query) (a d : ℕ) (S : Split n u a d)
def includesLine (q : Labels n → Ticket) (j : Fin S.count) :=
   ∀ l,(S.lines j).H l (q l)

theorem separate (D : Finset (Bucket n)) (q : Labels n → Ticket)
    (code : Fin S.count → Voucher n m)
    (inside : ∀ j,includesLine u a d S q j → (pairDraw n q).1∈D)
    (valid : ∀ j,includesLine u a d S q j →
       1 ≤ stamp k y p c v (pairDraw n q).1 (pairDraw n q).2 (code j))
    (uniq : ∀ j,includesLine u a d S q j → ∀ l,includesLine u a d S q l →
      code j=code l → j=l) :
    beforeLate u a d S q ≤ onSection D (admission k y p c v) q := by
  have e (j : Fin S.count) :
      poolMask (S.lines j).H q = Masks.ind (includesLine u a d S q j) := by
    by_cases h : includesLine u a d S q j
    · rw [show Masks.ind (includesLine u a d S q j)=1 by simp [Masks.ind,h]]
      exact prod_eq_one (fun l _ => by simp [Masks.ind,h l])
    rw [show Masks.ind (includesLine u a d S q j)=0 by simp [Masks.ind,h]]
    unfold includesLine at h
    push Not at h
    obtain ⟨l,nl⟩ := h
    exact prod_eq_zero (mem_univ l) (by simp [Masks.ind,nl])
  unfold beforeLate onSection
  simp_rw [e]
  split
  · rw [←stampSum]
    exact collectLines _ code _ (stampPos _ _ _ _ _ _ _) valid uniq
  next h =>
    exact le_of_eq (sum_eq_zero fun j _ => by
      simp [Masks.ind,show ¬includesLine u a d S q j from fun z => h (inside j z)])
#print axioms separate
end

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
#print axioms fromWitness
end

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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
