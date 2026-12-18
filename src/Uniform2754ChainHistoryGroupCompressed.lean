import Uniform2754ChainHistoryGroupMerge
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
open Finset Contacts Paired.ChainHistory Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H]

def Representative (u b : ℕ) (s : H → Kind) (G : Table H) (i a q l : ℕ) (C : ℚ) :=
  ∃ (v : H → Kind) (A W L : Finset H),
    (∀ c, (pool s c).card = (pool v c).card) ∧
    A ⊆ pool v .free ∧ W ⊆ pool v .older ∧ L ⊆ pool v .fresh ∧
    A.card = a ∧ W.card = q ∧ L.card = l ∧
    ∀ d : Fin 4, subtotal u b v (fun _ => d) G i A W L ≤ C

def Compressed (u b : ℕ) (s : H → Kind) (G : Table H) (i : ℕ) (R : Rows) :=
  ((pool s .older).Nonempty → Representative u b s G i 0 1 0 (R 1 0 true)) ∧
  ∀ t ≤ (pool s .free).card + (pool s .older).card, ∀ l ≤ (pool s .fresh).card,
    (t=1 → l=0 → 0 < (pool s .free).card) →
    Representative u b (merge ∘ s) G i t 0 l (R t l false)

theorem compressedCover {u b : ℕ} {s : H → Kind} {G : Table H} {i : ℕ} {R : Rows}
    (symm : Symm G) (compressed : Compressed u b s G i R) : Cover u b s G i R := by
  intro a ha q hq l hl
  change Representative u b s G i a q l (R (a+q) l (spikeW a q l))
  by_cases sp : spikeW a q l = true
  · rw [sp]
    simp [spikeW] at sp
    obtain ⟨rfl,rfl,rfl⟩ := sp
    exact compressed.1 (card_pos.mp hq)
  rw [Bool.eq_false_iff.mpr sp]
  obtain ⟨v,A',W',L',sizes,a',w',l',ea,ew,el,cert⟩ :=
    compressed.2 (a+q) (by omega) l hl (by
      simp [spikeW] at sp
      intro h z; by_contra! e; exact sp (by omega) (by omega) z)
  obtain ⟨A,sa,ca⟩ := exists_subset_card_eq ha
  obtain ⟨W,sw,cw⟩ := exists_subset_card_eq hq
  obtain ⟨L,sl,cl⟩ := exists_subset_card_eq hl
  refine ⟨s,A,W,L,fun _ => rfl,sa,sw,sl,ca,cw,cl,?_⟩
  intro d
  have dis : Disjoint A W := by
    apply disjoint_left.mpr
    intro j ja jw
    have h := (mem_filter.mp (sa ja)).2
    have g := (mem_filter.mp (sw jw)).2
    rw [h] at g
    contradiction
  have asub : A ∪ W ⊆ pool (merge ∘ s) .free := by
    intro j hj
    rcases mem_union.mp hj with h|h
    · exact mem_filter.mpr ⟨mem_univ _, by rw [Function.comp_apply,(mem_filter.mp (sa h)).2];rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, by rw [Function.comp_apply,(mem_filter.mp (sw h)).2];rfl⟩
  have lsub : L ⊆ pool (merge ∘ s) .fresh := by
    intro j hj; exact mem_filter.mpr ⟨mem_univ _, by rw [Function.comp_apply,(mem_filter.mp (sl hj)).2];rfl⟩
  rw [mergeLocal sa sw G i d (by rw [ca,cw,cl];exact Bool.eq_false_iff.mpr sp)]
  rw [exchange asub (empty_subset _) lsub a' w' l' sizes
    (by rw [card_union_of_disjoint dis,ca,cw,ea]) (by rw [card_empty,ew])
    (cl.trans el.symm) u b G symm i d]
  exact cert d

#print axioms compressedCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
