import Uniform2754IncompleteStoppedWeights
import Uniform2754ChainRepairGapPhysical
import Alias29CoverSplitRole

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

variable {k : Fin 3} {n i : ℕ} {x : Ticket} {b : Bucket n}
abbrev Trail (n : ℕ) := List (Cover.Mark (Fin n))

def actual (k : Fin 3) (i : ℕ) (x : Ticket) (b : Bucket n) (zs : Trail n) :=
  ∃ y g xs ys, Cover.Split (firstFrame k x i) (Event.tapes k b) (i+1) y g xs ys ∧ zs = xs ++ ys

theorem listed {zs : Trail n} (h : actual k i x b zs) :
    GapReceipt.Listed (firstFrame k x i) (Event.tapes k b) (i+1) 11 zs := by
  obtain ⟨y,g,xs,ys,e,rfl⟩ := h
  intro z hz
  rcases List.mem_append.mp hz with m|m
  · exact (Cover.Band.sided e.before z m).1
  exact (Cover.Band.sided e.after z m).1

/-- The two sides share one release history. Each owner is charged only at
its first mark, with all further marks on that same path. -/
theorem individualListed (z : Term k n i x) (early : i < 34) (xs : Trail n) :
    probability (fun b => history z.box b ∧
      GapReceipt.Listed (firstFrame k x i) (Event.tapes k b) (i+1) 11 xs) ≤
      z.weight * 2 * (∏ a ∈ owners xs, z.state.fee a) * returnPrice xs := by
  let P := fun b => history z.box b ∧
      GapReceipt.Listed (firstFrame k x i) (Event.tapes k b) (i+1) 11 xs
  rw [Term.weight_eq]
  by_cases ok : ∃ b, P b
  · obtain ⟨b,h⟩ := ok
    have e := h.2
    let T := owners xs
    let v := z.state
    let R := T \ (v.U ∪ v.C)
    let U := T ∩ v.U
    let C := T ∩ v.C
    have eq : T = R ∪ U ∪ C := by ext; simp [R,U,C];tauto
    have own (a) (m : a∈R∪U∪C) : a∈T := eq.symm ▸ m
    have age (a) (m : a∈T) := (e _ (headSpec a m).1).1
    have left : Disjoint U R := disjoint_left.mpr fun _ u r =>
      (mem_sdiff.mp r).2 (mem_union_left _ (mem_inter.mp u).2)
    have right : Disjoint C (R ∪ U) := by
      refine disjoint_left.mpr ?_
      intro a c m
      rcases mem_union.mp m with r|u
      · exact (mem_sdiff.mp r).2 (mem_union_right _ (mem_inter.mp c).2)
      exact disjoint_left.mp v.separate (mem_inter.mp c).2 (mem_inter.mp u).2
    let desc : GapReceipt.Description k n i xs.length x z.box v.rate T P :=
      { R:=R,U:=U,C:=C,z:=heads xs,r:=v.r,d:=v.d,inner:=v.inner,
        height:=11,p:=Event.tapes k b,xs:=xs,size:=rfl,validCover:=e,cap:=le_rfl,
        split:=eq,left:=left,right:=right,
        marks:=fun a m => ⟨(headSpec a (own a m)).1,(headSpec a (own a m)).2.1⟩,
        bounds:=fun a m => by have := age a (own a m);omega,
        valid:=fun a m => v.valid a (mem_sdiff.mp m).2,
        site:=fun a m => v.site a (mem_sdiff.mp m).2 _ (h.1 a),
        unique:=fun a m => v.unique a (mem_sdiff.mp m).2,
        stable:=fun a m => v.stable a (mem_sdiff.mp m).2 _ (by omega)
          (by have := age a (mem_sdiff.mp m).1;omega),
        untouched:=by
          intro a m
          rw [v.untouched a (mem_inter.mp m).2]
          exact GapReceipt.separateTrue _ _,
        center:=fun a m => v.center a (mem_inter.mp m).2,
        stay:=fun a m => v.stay a (mem_inter.mp m).2 _ (by omega)
          (by have := age a (mem_inter.mp m).1;omega),
        covered:=by
          intro c hc
          refine ⟨hc.1,fun a ha => ?_⟩
          have u := (hc.2 _ (headSpec a ha).1).2.2.2
          rw [(headSpec a ha).2.1] at u
          exact u,
        priced:=by
          intro a m
          simpa [GapReceipt.tagRate,U,C,m,Incoming.rate] using GapReceipt.tagLe i v.U v.C v.r v.d a }
    have q := GapReceipt.shapePrice desc e le_rfl (by omega) (fun _ _ => rfl)
      (fun a _ => (v.exposed a).later (Nat.le_add_right _ _))
    exact le_trans (probMono (fun c hc => ⟨hc,fun u hu => (hc.2 _ hu).2.2.2⟩)) q
  have zero : probability P=0 := by simp [probability,avg,Masks.ind,not_exists.mp ok]
  change probability P ≤ _
  rw [zero,bitsPrice]
  exact mul_nonneg (mul_nonneg (mul_nonneg (probNN _) (by norm_num))
    (prod_nonneg fun a _ => z.state.nn a)) (by positivity)

theorem individual (z : Term k n i x) (early : i < 34) (xs : Trail n) :
    probability (fun b => history z.box b ∧ actual k i x b xs) ≤
      z.weight * 2 * (∏ a ∈ owners xs, z.state.fee a) * returnPrice xs := by
  exact (probMono (fun _ h => ⟨h.1,listed h.2⟩)).trans (individualListed z early xs)

def realizes (k : Fin 3) (i : ℕ) (x : Ticket) (u : Pattern) (b : Bucket n) :=
  ∃ xs, code xs=u ∧ actual k i x b xs

theorem injections (z : Term k n i x) (early : i < 34) (u : Pattern) :
    probability (fun b => history z.box b ∧ realizes k i x u b) ≤
      z.weight * 2 * (1/2:ℚ)^u.bits * orderedCost univ z.state.fee u.degree := by
  let B := fun S (σ : Equiv.Perm (Fin u.degree)) (b : Bucket n) =>
    history z.box b ∧ ∃ xs, code xs=u ∧ owners xs=S ∧ keys S σ=names xs ∧ actual k i x b xs
  apply orderedUnion _ _ _ _ _ B
  · rintro b ⟨a,xs,q,d⟩
    have t : (owners xs).card=u.degree := congrArg Pattern.degree q
    obtain ⟨σ,w⟩ := nameKeys xs t
    exact ⟨_,mem_powersetCard.mpr ⟨subset_univ _,t⟩,σ,a,xs,q,rfl,w,d⟩
  intro S _ σ
  by_cases t : ∃ b, B S σ b
  · obtain ⟨_,_,xs,q,r,v,_⟩ := t
    have w := individual z early xs
    have bits : extraBits xs=u.bits := congrArg Pattern.bits q
    rw [r,bitsPrice,bits,mul_right_comm] at w
    refine le_trans ?_ w
    apply probMono
    rintro b ⟨a,ys,q',_,v',hit⟩
    have same := q.trans q'.symm
    have eq : xs=ys := recover (congrArg Pattern.route same) (congrArg Pattern.order same)
      (v.symm.trans v')
    rw [eq]
    exact ⟨a,hit⟩
  have zero : probability (B S σ)=0 := by simp [probability,avg,Masks.ind,not_exists.mp t]
  rw [zero]
  exact mul_nonneg (mul_nonneg (mul_nonneg (z.weight_eq.symm ▸ probNN _) (by norm_num)) (by positivity)) (prod_nonneg (fun a _ => z.state.nn a))

#print axioms injections
theorem realizedDegree {u : Pattern} (h : realizes k i x u b) : u.degree ≤ n := by
  obtain ⟨xs,rfl,_⟩ := h
  exact (card_le_univ (owners xs)).trans (by simp)

theorem patternMoment (hn : 0 < n) (early : i < 34) (u : Pattern) :
    probability (fun b : Bucket n => gapAt i k n b x ∧ realizes k i x u b) ≤
      2 * (1/2:ℚ)^u.bits * moment (family k x hn (by omega : i<44)) u.degree := by
  unfold moment
  rw [mul_sum]
  refine bucketUnion _ _ (fun z b => history z.box b ∧ realizes k i x u b) _ ?_ ?_
  · rintro b ⟨h,r⟩
    obtain ⟨z,hz,hb⟩ := cover hn (by omega : i<44) b h
    exact ⟨z,hz,hb,r⟩
  intro z _
  exact (injections z early u).trans (le_of_eq (by ring))

def chooseTrail (k : Fin 3) (i : ℕ) (x : Ticket)
    (b : {b : Bucket n // gapAt i k n b x}) : {xs : Trail n // actual k i x b.val xs} := by
  apply Classical.indefiniteDescription
  obtain ⟨_,y,g,xs,ys,e⟩ := Cover.selectGap k b.property
  exact ⟨xs++ys,y,g,xs,ys,e,rfl⟩

def patterns (k : Fin 3) (n i : ℕ) (x : Ticket) :=
  univ.image (fun b => code (chooseTrail (n:=n) k i x b).val)

theorem patternDegree (u : Pattern) (hu : u ∈ patterns k n i x) : u.degree ≤ n := by
  obtain ⟨b,_,rfl⟩ := mem_image.mp hu
  exact realizedDegree (b:=b.val) ⟨_,rfl,(chooseTrail k i x b).property⟩

theorem gapMoments (k : Fin 3) (x : Ticket) (hn : 0 < n) (early : i < 34) :
    probability (fun b : Bucket n => gapAt i k n b x) ≤
      ∑ u ∈ patterns k n i x, 2 * (1/2:ℚ)^u.bits *
        moment (family k x hn (by omega : i<44)) u.degree := by
  refine bucketUnion _ _ (fun u b => gapAt i k n b x ∧ realizes k i x u b) _ ?_
    (fun u _ => patternMoment hn early u)
  intro b h
  let a : {b : Bucket n // gapAt i k n b x} := ⟨b,h⟩
  exact ⟨_,mem_image_of_mem _ (mem_univ a),h,_,rfl,(chooseTrail k i x a).property⟩

#print axioms gapMoments
#print axioms patternDegree
#print axioms individualListed
#print axioms individual
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
