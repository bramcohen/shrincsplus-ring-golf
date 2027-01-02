import Alias29PinAllTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
def stamp (w : Path) (e : Pin) := ∃ d : Fin 8,∃ j ≤ 8-d.val,∃ x : ℤ,
  0 ≤ x ∧ x ≤ size j/2 ∧ e=letter w d (j,x)
def valid (w : Path) (R : Ranks H) (g : H → Status) (t : Whole H) :=
  (∀ j e,t.marks j=some e → stamp w e) ∧ t.possible w R g
theorem statusAge {s : Status} {r : Run} {o : Option Pin}
    (v : bandValid s r o) (h : s=.pending ∨ s=.centered) : mature s r o := by
  rcases h with rfl|rfl
  · exact ⟨fun _ => trivial,fun _ _ => trivial⟩
  have a := v.2.1
  constructor
  · intro l
    rw [farStart l] at a
    contradiction
  intro z l
  rw [(v.2.2 z l).1] at a
  contradiction
variable {x : H → X × Column} {r : H → Run} {b : Column} {l : Rows H}
theorem marksCorrect (old : ∀ j, ∀ x ∈ S j, (p x).site 36=w.site 36 ↔ (g j).live=true)
    (sub : ∀ j, (x j).1 ∈ S j) (runs : ∀ j, Models8 (p (x j).1) w (r j))
    (e : exactRows (fun j => completePath (p (x j).1) (x j).2) (completePath w b) R l) :
    let o := labels (indexed l e.keys) (stamped w l)
    ∀ j, bandValid (g j) (r j) (o j) ∧ (∀ e,o j=some e → stamp w e) ∧
      x j ∈ bandBox p w (S j) (r j) (o j) ∧
      (Affects (realize ((p (x j).1).site 44) (x j).2) (realize (w.site 44) b) → o j=none) := by
  let f := indexed l e.keys
  intro o j
  have fit : ((r j).atSlot 0).central=(g j).live :=
    Bool.eq_iff_iff.mpr ((center8 (runs j)).symm.trans (old j _ (sub j)))
  by_cases z : ∃ i, f i=j
  · obtain ⟨i,rfl⟩ := z
    have u : o (f i)=some (stamped w l i) := f.injective.extend_apply _ _ _
    rw [u]
    have dark : r (f i)=.dark := by
      apply silent8 (runs _)
      refine ⟨trivial,fun n hn => ?_⟩
      rw [←extSlot _ _ (x (f i)).2 b hn]
      exact (e.free i).1 n hn
    refine ⟨⟨(runs _).1,fit,?_⟩,?_,?_,?_⟩
    · rintro z q
      rw [←Option.some.inj q]
      exact ⟨dark,by unfold stamped letter; simp only;omega⟩
    · intro z q
      rw [←Option.some.inj q]
      obtain ⟨h1,h2,h3⟩ := halfSmall (e.active i) (List.get_mem _ i.2)
      exact ⟨i.1,_,h1,_,h2.1,h3,rfl⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨sub _,mem_univ _⟩,stampHit e i⟩
    intro h
    exact (allFree (lastMark (e.active i) (List.get_mem _ i.2)) i.1.isLt h).elim
  have u : o j=none := Function.extend_apply' _ _ _ z
  rw [u]
  exact ⟨⟨(runs j).1,fit,fun _ q => nomatch q⟩,(fun _ q => nomatch q),
    mem_product.mpr ⟨mem_filter.mpr ⟨sub j,runs j⟩,mem_univ _⟩,fun _ => rfl⟩
theorem wholePick (old : ∀ j, ∀ x ∈ S j, (p x).site 36=w.site 36 ↔ (g j).live=true) (plain : ∀ j,g j=.pending ∨ g j=.centered)
    (sub : ∀ j, (x j).1 ∈ S j)
    (e : exactRows (fun j => completePath (p (x j).1) (x j).2) (completePath w b) R l)
    (q : Guard (fun j => realize ((p (x j).1).site 44) (x j).2) (realize (w.site 44) b)) :
    ∃ t : Whole H, valid w R g t ∧ x ∈ t.winning p w S b := by
  choose run runs using fun j => classify8 (p (x j).1) w
  obtain ⟨s,u,h,f⟩ := fourGuard q
  let t : Whole H := ⟨run,labels (indexed l e.keys) (stamped w l),s⟩
  have z := marksCorrect old sub runs e
  have effects (j) (v : j ∈ s) := endEffect (runs j) (f j v)
  have good : t.fits g := ⟨fun j => (z j).1,fun j v =>
    ⟨(z j).2.2.2 (f j v),(effects j v).1⟩⟩
  refine ⟨t,⟨fun j => (z j).2.1,good,u,?_,l,indexed l e.keys,e.layout.1,
    paidLayout runs e,rfl,e.bound⟩,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,h⟩⟩
  · intro j
    exact statusAge (good.1 j) (plain j)
  intro j
  rw [Whole.space]
  split
  · rename_i v
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨sub j,runs j⟩,(effects j v).2⟩,mem_univ _⟩
  exact (z j).2.2.1
#print axioms wholePick
end

variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
structure Input (p : X → Path) (w : Path) (S : Finset X) (g : Status) (W : Bool → ℚ) : Prop where
  basic : g=.pending ∨ g=.centered
  low : ∀ e,0≤W e
  start : ∀ x ∈ S,(p x).site 36=w.site 36 ↔ g.live=true
  runs : ∀ r : Run,r.valid8 → (r.atSlot 0).central=g.live →
    ((pool p w S r).card:ℚ) ≤ bits8 r*W (decide (r.toll=1))
  guard : ∀ y ∈ regions (w.site 44),((S.filter fun x => (p x).site 44=y).card:ℚ) ≤ W true
  marks : ∀ e, stamp w e → ((bandBox p w S .dark (some e)).card:ℚ) ≤ W true*1020
def pay (W : H → Bool → ℚ) (k : Bundle8 H) :=
  (dummy8 k).raw * ∏ j,W j (decide (j ∈ k.1))
variable (t : Whole H)
def base (W : H → Bool → ℚ) (j : H) :=
  bits8 (t.run j)*W j (decide (t.active j))
def cash (W : H → Bool → ℚ) (j : H) :=
  base t W j * (if j ∈ t.team then volume (t.live j) else 1)*1020
theorem band (h : ∀ j, Input p w (S j) (g j) (W j)) (v : valid w R g t)
    (j : H) (hj : j ∉ t.team) :
    ((t.space p w S j).card:ℚ) ≤ cash t W j := by
  have k := v.2.1.1 j
  rw [cash,Whole.space,if_neg hj,if_neg hj,mul_one,base]
  cases e : t.marks j with
  | none =>
    rw [bandBox,card_product,card_univ,cardColumn,Nat.cast_mul,Nat.cast_ofNat]
    simpa [Whole.active,e,hj] using
      mul_le_mul_of_nonneg_right ((h j).runs _ k.1 k.2.1) (by norm_num : (0:ℚ)≤1020)
  | some z =>
    have d := (k.2.2 z e).1
    simpa [Whole.active,e,d,bits8,Run.first8,Run.finalBit8] using (h j).marks z (v.1 j z e)
theorem one (h : ∀ j,Input p w (S j) (g j) (W j)) (v : valid w R g t)
    (j : ↥t.team) (y : Site × Column) :
    (((t.space p w S j.val).filter (fun x => extractSite p x=y)).card:ℚ) ≤
      cash t W j.val * (side (w.site 44) (t.live j.val) y.1/Fintype.card Column) := by
  have k := v.2.1.1 j.val
  have q := v.2.1.2 _ j.property
  rw [cash,if_pos j.property,Whole.space,if_pos j.property,cardColumn,Nat.cast_ofNat,
    ←mul_div_assoc,mul_right_comm _ _ (1020:ℚ),mul_assoc _ (volume _),sideWeight]
  refine (Nat.cast_le.mpr (fiberPicked ..)).trans ?_
  split
  · rename_i hy
    rw [mul_one,mul_div_cancel_right₀ _ (by norm_num : (1020:ℚ)≠0)]
    cases l : t.live j.val with
    | true =>
      have n : t.run j.val≠.dark := by intro e;rw [Whole.live,e] at l;contradiction
      refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ?_
      simpa [base,Whole.active,n,q.1] using (h j.val).runs _ k.1 k.2.1
    | false =>
      have d := q.2.resolve_left (by simp [l])
      rw [allowed,l,if_neg (by decide)] at hy
      refine (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))).trans ?_
      simpa [base,Whole.active,d,j.property,bits8,Run.first8,Run.finalBit8] using (h j.val).guard _ hy
  simp
#print axioms one
theorem invoice (h : ∀ j, Input p w (S j) (g j) (W j)) (v : valid w R g t) :
    (∑ a ∈ Fintype.piFinset (t.space p w S),
      fraction (w.site 44) (observe t.team (fun _ => extractSite p) a)) ≤
      1020^(Fintype.card H)*pay W (tag8 t) := by
  have k := priceWitness t.team (fun _ => extractSite p) (t.space p w S) (cash t W)
    (w.site 44) t.faces (one t h v) (band t h v)
  refine k.trans (le_of_eq ?_)
  simp only [cash,prod_mul_distrib,prod_const,card_univ,←prod_filter,filter_mem_eq_inter,
    univ_inter,prod_subtype t.team (fun _ => Iff.rfl)]
  rw [mul_right_comm _ _ (jointPrice _),mul_assoc _ (∏ _ : ↥t.team,_)]
  have m := mergedJoint t.faces (by rw [Fintype.card_coe];exact v.2.2.1)
  simp only [Whole.faces,volume] at m ⊢
  refine Eq.trans (congrArg (fun a : ℚ => (∏ x, base t W x)*a*1020^Fintype.card H) m) ?_
  simp only [pay,tag8,dummy8,Whole.raw,Whole.mergedFee,Whole.faces,Whole.live,base,prod_mul_distrib,
    Whole.used,mem_filter,mem_univ,true_and]
  ring_nf; rfl
theorem passBill (h0 : ∀ j,Input p w (S j) (g j) (W j)) (v : valid w R g t) :
    (∑ b, ((t.winning p w S b).card:ℚ)) ≤
      1020^(Fintype.card H+1)*pay W (tag8 t) := by
  have h (a : H → X × Column) :
      (∑ b : Column, if t.succeeds p w a b then (1:ℚ) else 0) =
      1020 * fraction (w.site 44) (observe t.team (fun _ => extractSite p) a) := by
    rw [PhysicalRanks.fraction,Masks.pass,mul_sum]
    apply sum_congr rfl
    intro b _
    rw [←mul_assoc,PhysicalRanks.uniform,show (1020:ℚ)*(1/1020)=1 by norm_num,one_mul]
    rfl
  simp only [Whole.winning,←sum_boole]
  rw [sum_comm]
  simp_rw [h,←mul_sum]
  exact (mul_le_mul_of_nonneg_left (invoice t h0 v) (by norm_num : (0:ℚ) ≤ 1020)).trans
    (le_of_eq (by rw [pow_succ];ring))
theorem allBill (h0 : ∀ j, Input p w (S j) (g j) (W j)) (R : Ranks H) :
    ∃ A : Finset (Whole H), (∀ t ∈ A, valid w R g t) ∧
    (∑ b, ((finalSpace p w S R b).card:ℚ)) ≤
      1020^(Fintype.card H+1)* ∑ t ∈ A, pay W (tag8 t) := by
  let B := fun b => finalSpace p w S R b
  have existsPlan (b : Column) (x : ↥(B b)) :
      ∃ t : Whole H, valid w R g t ∧ x.val ∈ t.winning p w S b := by
    obtain ⟨v,q⟩ := mem_filter.mp x.property
    obtain ⟨l,e⟩ := visitRows q.1
    exact wholePick (fun j => (h0 j).start) (fun j => (h0 j).basic) (x:=x.val) (R:=R) (b:=b)
      (fun j => (mem_product.mp (Fintype.mem_piFinset.mp v j)).1) e q.2
  choose f hf using existsPlan
  let A := univ.biUnion fun b => univ.image (f b)
  have ok : ∀ t ∈ A, valid w R g t := by
    intro t e
    obtain ⟨b,_,m⟩ := mem_biUnion.mp e
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact (hf b x).1
  refine ⟨A,ok,?_⟩
  have cover (b : Column) : ((B b).card:ℚ) ≤ ∑ t ∈ A, ((t.winning p w S b).card:ℚ) := by
    rw [←Nat.cast_sum]
    apply Nat.cast_le.mpr
    refine le_trans (card_le_card ?_) (card_biUnion_le (s:=A) (t:=fun t => t.winning p w S b))
    intro x hx
    exact mem_biUnion.mpr ⟨f b ⟨x,hx⟩,mem_biUnion.mpr ⟨b,mem_univ _,
      mem_image_of_mem _ (mem_univ _)⟩,(hf b ⟨x,hx⟩).2⟩
  refine (sum_le_sum (fun b _ => cover b)).trans ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum (fun t ht => passBill t h0 (ok t ht))
theorem finalAverage (h0 : ∀ j, Input p w (S j) (g j) (W j)) (R : Ranks H) :
    ∃ A : Finset (Whole H), (∀ t ∈ A, valid w R g t) ∧
    (∑ a ∈ Fintype.piFinset S, finalMean w (p ∘ a) R) ≤ ∑ t ∈ A, pay W (tag8 t) := by
  obtain ⟨A,v,k⟩ := allBill h0 R
  refine ⟨A,v,?_⟩
  simp only [finalMean,avg,←sum_div,Fintype.card_fun,cardColumn,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_div,show (1020:ℚ) * 1020^Fintype.card H=1020^(Fintype.card H+1)
    by rw [pow_succ,mul_comm],div_le_iff₀ (by positivity)]
  rw [mul_comm] at k
  refine le_trans (le_of_eq ?_) k
  let f := fun a : H → X × Column => ∑ b, Masks.ind
    (finalEight w (fun j => p (a j).1) R b (fun j => (a j).2))
  refine (pairSum S f).trans ?_
  unfold f
  rw [sum_comm]
  simp only [finalSpace,Masks.ind,sum_boole]
#print axioms finalAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
