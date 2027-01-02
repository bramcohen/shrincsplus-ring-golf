import Uniform2754HighSourceOrbitLink
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 19000
set_option linter.constructorNameAsVariable false

section
open Finset Contacts Batch Rolling
set_option maxHeartbeats 3500000
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
section
set_option maxHeartbeats 2800000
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
end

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
end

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
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
