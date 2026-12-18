import Uniform2754OutsideTripleOverlapTraffic
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

private theorem ordered (P : ℕ → Prop) (j : ℕ) :
    ∃ T : List ℕ,T.Pairwise (· > ·) ∧ ∀ t, t ∈ T ↔ t < j ∧ P t := by
  induction j with
  | zero => exact ⟨[],by simp⟩
  | succ j ih =>
    obtain ⟨T,sorted,mem⟩ := ih
    by_cases h : P j
    · refine ⟨j::T,List.pairwise_cons.mpr ⟨fun t ht => ((mem t).mp ht).1,sorted⟩,?_⟩
      intro t
      rw [List.mem_cons,mem]
      by_cases e : t=j
      · subst t; simp [h]
      simp [e,show t<j+1 ↔ t<j by omega]
    refine ⟨T,sorted,fun t => ?_⟩
    rw [mem]
    by_cases e : t=j
    · subst t; simp [h]
    rw [show t<j+1 ↔ t<j by omega]

theorem cover {j : ℕ} {k : Fin 3} {n : ℕ} {a : Bucket n} {r : Ticket}
    (hj : j ≤ 27) (h : deepAt j k n a r) :
    ∃ (D : Traffic n) (T : List ℕ), T.Pairwise (· > ·) ∧ (∀ t∈T,t<j) ∧
      (∀ t∈T, repair t k n a r) ∧ (∀ t<j, t∈T ∨ ∃ i,t∈D.times i) ∧
      D.Live k r a ∧ (∀ i,∀ u∈D.times i,DirectBy k u r (a i)) := by
  let pay := fun t => ∃ i, DirectBy k t r (a i)
  let center := fun (i : Fin n) (t : ℕ) => (Event.path k (a i)).site t = (Event.path k r).site t
  let slots := fun (i : Fin n) => (range j).filter fun t => ∃ e : pay t, Classical.choose e = i
  let home := fun (i : Fin n) => (range (j+1)).filter (center i)
  let starts := fun (i : Fin n) => (range j).filter fun t => ¬ center i t ∧ center i (t+1)
  have slot (i) (t) (ht : t∈slots i) : t<j ∧ DirectBy k t r (a i) := by
    obtain ⟨lo,e,eq⟩ := mem_filter.mp ht
    exact ⟨mem_range.mp lo,eq ▸ Classical.choose_spec e⟩
  have unique (t : ℕ) : (univ.filter fun i => t ∈ slots i).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi l hl
    obtain ⟨e,p⟩ := (mem_filter.mp (mem_filter.mp hi).2).2
    obtain ⟨f,q⟩ := (mem_filter.mp (mem_filter.mp hl).2).2
    exact p.symm.trans q
  have startLt (i) (t) (ht : t ∈ starts i) : t<44 :=
    lt_trans (mem_range.mp (mem_filter.mp ht).1) (by omega)
  have homeLe (i) (t) (ht : t ∈ home i) : t≤44 := by
    have p := mem_range.mp (mem_filter.mp ht).1
    omega
  have tr (i) (t) (ht : t+1 ∈ home i) : t ∈ home i ∨ t ∈ starts i := by
    obtain ⟨lt,eq⟩ := mem_filter.mp ht
    have bound := mem_range.mp lt
    by_cases e : center i t
    · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),e⟩)
    exact Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega),e,eq⟩)
  let D : Traffic n := {
    times := slots
    limit := fun i t ht => lt_trans (slot i t ht).1 (by omega)
    single := unique
    starts := starts
    centers := home
    startsLt := startLt
    centersLe := homeLe
    trace := tr }
  obtain ⟨T,sorted,mem⟩ := ordered (fun t => ¬ pay t) j
  refine ⟨D,T,sorted,fun t ht => ((mem t).mp ht).1,?_,?_,?_,fun i t ht => (slot i t ht).2⟩
  · intro t ht
    obtain ⟨lt,no⟩ := (mem t).mp ht
    exact ⟨h.1.1 t (by omega),fun d => no ((witnessIff k t r a).mp d)⟩
  · intro t lt
    by_cases p : pay t
    · exact Or.inr ⟨Classical.choose p,mem_filter.mpr ⟨mem_range.mpr lt,p,rfl⟩⟩
    exact Or.inl ((mem t).mpr ⟨lt,p⟩)
  refine ⟨?_,?_,fun i t ht => (mem_filter.mp (show t ∈ home i from ht)).2⟩
  · intro i t ht
    obtain ⟨lt,d⟩ := slot i t ht
    by_cases e : center i t
    · exact Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega),e⟩)
    exact Or.inl (byUsed d e)
  intro i t ht
  obtain ⟨ne,eq⟩ := (mem_filter.mp (show t ∈ starts i from ht)).2
  refine ⟨⟨ne,?_⟩,eq⟩
  have pos : (Event.tapes k a).pos i (t+1) = (Event.path k r).site (t+1) := eq
  rw [pos,Path.follows]
  cases (Event.path k r).dir t <;> simp

#print axioms cover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
