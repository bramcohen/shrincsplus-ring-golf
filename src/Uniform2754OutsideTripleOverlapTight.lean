import Uniform2754OutsideTripleOverlapCover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 22000
variable {n : ℕ}

structure Tight (D : Traffic n) (j : ℕ) (T : List ℕ) : Prop where
  limitSlot : ∀ i,∀ u∈D.times i,u<j
  free : ∀ i,∀ u∈D.times i,u∉T
  coverSlot : ∀ u<j,u∈T ∨ ∃ i,u∈D.times i
  needed : ∀ i,∀ u∈D.centers i,∃ v∈D.times i,u≤v ∧ ∀ l,u≤l → l≤v → l∈D.centers i
  startsNeeded : ∀ i,∀ u∈D.starts i,u+1∈D.centers i

private theorem first {p : Fin n → Prop} (h : ∃ i,p i) : ∃ i,p i ∧ ∀ l < i,¬p l := by
  let S := univ.filter p
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  refine ⟨S.min' hs,(mem_filter.mp (min'_mem S hs)).2,?_⟩
  intro l lt hl
  exact lt.not_ge (min'_le S l (mem_filter.mpr ⟨mem_univ _,hl⟩))

theorem tightCover {j : ℕ} {k : Fin 3} {a : Bucket n} {r : Ticket}
    (hj : j ≤ 27) (h : deepAt j k n a r) :
    ∃ (D : Traffic n) (T : List ℕ), T.Pairwise (· > ·) ∧ (∀ t∈T,t<j) ∧
      (∀ t∈T, repair t k n a r) ∧ D.Tight j T ∧ D.Live k r a ∧
      (∀ i,∀ u∈D.times i,DirectBy k u r (a i)) ∧
      (∀ i,∀ u∈D.times i,∀ l < i,¬DirectBy k u r (a l)) := by
  obtain ⟨A,T,sorted,pre,miss,allSlots,_,pay⟩ := cover hj h
  let center := fun (i : Fin n) (t : ℕ) => (Event.path k (a i)).site t = (Event.path k r).site t
  let slots := fun (i : Fin n) => (range j).filter fun t =>
    DirectBy k t r (a i) ∧ ∀ l < i,¬DirectBy k t r (a l)
  let home := fun (i : Fin n) => (range j).filter fun u =>
    ∃ v∈slots i,u≤v ∧ ∀ l,u≤l → l≤v → center i l
  let starts := fun (i : Fin n) => (range j).filter fun t => ¬center i t ∧ t+1∈home i
  have slot (i) (t) (ht : t∈slots i) :
      t<j ∧ DirectBy k t r (a i) ∧ ∀ l < i,¬DirectBy k t r (a l) :=
    ⟨mem_range.mp (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  have unique (t : ℕ) : (univ.filter fun i => t ∈ slots i).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi l hl
    obtain ⟨_,di,fi⟩ := slot i t (mem_filter.mp hi).2
    obtain ⟨_,dl,fl⟩ := slot l t (mem_filter.mp hl).2
    rcases lt_trichotomy i l with e|e|e
    · exact False.elim (fl i e di)
    · exact e
    exact False.elim (fi l e dl)
  have startLt (i) (t) (ht : t ∈ starts i) : t<44 :=
    lt_trans (mem_range.mp (mem_filter.mp ht).1) (by omega)
  have homeLe (i) (t) (ht : t ∈ home i) : t≤44 := by
    have p := mem_range.mp (mem_filter.mp ht).1
    omega
  have homeAt (i) (u) (ht : u ∈ home i) : center i u := by
    obtain ⟨v,_,e,c⟩ := (mem_filter.mp ht).2
    exact c u le_rfl e
  have tr (i) (t) (ht : t+1 ∈ home i) : t ∈ home i ∨ t ∈ starts i := by
    obtain ⟨lt,v,hv,lo,c⟩ := mem_filter.mp ht
    have bound := mem_range.mp lt
    by_cases e : center i t
    · refine Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),v,hv,by omega,?_⟩)
      intro l a b
      by_cases eq : l=t
      · exact eq.symm ▸ e
      exact c _ (by omega) b
    exact Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega),e,ht⟩)
  let D : Traffic n := {
    times := slots
    limit := fun i t ht => lt_trans (slot i t ht).1 (by omega)
    single := unique
    starts := starts
    centers := home
    startsLt := startLt
    centersLe := homeLe
    trace := tr }
  refine ⟨D,T,sorted,pre,miss,?_,?_,fun i t ht => (slot i t ht).2.1,fun i t ht => (slot i t ht).2.2⟩
  · refine ⟨fun i t ht => (slot i t ht).1,?_,?_,?_,?_⟩
    · intro i u hu e
      exact (miss u e).2 ((witnessIff k u r a).mpr ⟨i,(slot i u hu).2.1⟩)
    · intro u hu
      rcases allSlots u hu with m|⟨i,w⟩
      · exact Or.inl m
      obtain ⟨l,d,f⟩ := first (p:=fun l => DirectBy k u r (a l)) ⟨i,pay i u w⟩
      exact Or.inr ⟨l,mem_filter.mpr ⟨mem_range.mpr hu,d,f⟩⟩
    · intro i u hu
      obtain ⟨v,hv,lo,c⟩ := (mem_filter.mp (show u∈home i from hu)).2
      refine ⟨v,hv,lo,fun l a b => ?_⟩
      exact mem_filter.mpr ⟨mem_range.mpr (b.trans_lt (slot i v hv).1),v,hv,b,
        fun z g r => c z (a.trans g) r⟩
    · intro i t ht
      exact (mem_filter.mp (show t∈starts i from ht)).2.2
  refine ⟨?_,?_,homeAt⟩
  · intro i t ht
    obtain ⟨lt,d,_⟩ := slot i t ht
    by_cases e : center i t
    · refine Or.inr (mem_filter.mpr ⟨mem_range.mpr lt,t,ht,le_rfl,?_⟩)
      intro l a b
      exact (le_antisymm b a).symm ▸ e
    exact Or.inl (byUsed d e)
  intro i t ht
  obtain ⟨ne,here⟩ := (mem_filter.mp (show t ∈ starts i from ht)).2
  have eq := homeAt i _ here
  refine ⟨⟨ne,?_⟩,eq⟩
  have pos : (Event.tapes k a).pos i (t+1) = (Event.path k r).site (t+1) := eq
  rw [pos,Path.follows]
  cases (Event.path k r).dir t <;> simp

#print axioms tightCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
