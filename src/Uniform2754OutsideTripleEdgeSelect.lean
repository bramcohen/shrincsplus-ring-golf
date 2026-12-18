import Uniform2754OutsideTripleEdgePrefix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Contacts Batch Finset Uniform2754.HighSource Cover
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000

variable {k : Fin 3} {n i h : ℕ} {x : Ticket} {H : Fin n → Ticket → Prop}

theorem selected (v : Incoming k n i x H) (hh : h≤11) (last : i+h≤44)
    {xs ys : List (Cover.Mark (Fin n))} {b : Bucket n}
    (e : realization k x i h b xs) (incoming : history H b)
    (sub : ys ⊆ xs) (long : 11 ≤ xs.length) :
    probability (fun a => history H a ∧ shape k (Event.path k x) i ys a) ≤
      probability (history H) * 2 * ∏ a ∈ owners ys,v.fee a := by
  let T := owners ys
  let R := T \ (v.U ∪ v.C)
  let U := T ∩ v.U
  let C := T ∩ v.C
  have split : owners ys=R ∪ U ∪ C := by
    ext a
    simp only [T,R,U,C,mem_union,mem_sdiff,mem_inter]
    tauto
  have mem (a : Fin n) (ha : a∈R ∪ U ∪ C) : a∈owners ys := split.symm ▸ ha
  have bounds (a : Fin n) (ha : a∈owners ys) : i+1+(heads ys a).i≤44 := by
    have q : (heads ys a).i<h := (Cover.Band.Trail.after _ e _ (sub (headSpec a ha).1)).1.1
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
  have paid (a : Fin n) (ha : a∈owners ys) : baseRate i U C v.r v.d a ≤ v.rate a := by
    simp [baseRate,Incoming.rate,U,C,T,ha]

  have covered (a : Bucket n) (q : history H a ∧ shape k (Event.path k x) i ys a) :
      history H a ∧ ∀ z ∈ owners ys, matchesAt k (Event.path k x) i (heads ys z) (a z) := by
    refine ⟨q.1,?_⟩
    intro z hz
    have r := headSpec z hz
    simpa only [r.2.1] using q.2 _ r.1
  have p : Uniform2754.HighSource.sizeFactor xs.length = 2 := if_pos long
  rw [←p]
  apply descriptionCost (rates:=v.rate)
  refine ⟨R,U,C,heads ys,v.r,v.d,v.inner,h,Event.tapes k b,xs,rfl,e,hh,split,left,right,
    fun a ha => ⟨sub (headSpec a (mem a ha)).1,(headSpec a (mem a ha)).2.1⟩,
    fun a ha => bounds a (mem a ha),
    fun a ha => v.valid a (mem_sdiff.mp ha).2,
    fun a ha => v.site a (mem_sdiff.mp ha).2 (b a) (incoming a),
    fun a ha => v.unique a (mem_sdiff.mp ha).2,
    fun a ha => v.stable a (mem_sdiff.mp ha).2 _ (by omega) (bounds a (mem_sdiff.mp ha).1),
    fun a ha => v.untouched a (mem_inter.mp ha).2,
    fun a ha => v.center a (mem_inter.mp ha).2,
    fun a ha => v.stay a (mem_inter.mp ha).2 _ (by omega) (bounds a (mem_inter.mp ha).1),
    covered,paid⟩

#print axioms selected
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
