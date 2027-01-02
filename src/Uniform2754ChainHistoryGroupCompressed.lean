import Uniform2754ChainHistoryGroupStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
open Finset Contacts Paired.ChainHistory Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
section
variable {H : Type} [Fintype H] [DecidableEq H]

def merge : Kind → Kind
  | .older => .free
  | c => c

theorem menuEq (u b : ℕ) (c : Kind) : choices u b c = choices u b (merge c) := by
  cases c <;> rfl

def mergedKeys (u b : ℕ) (s : H → Kind) : Keys u b s ≃ Keys u b (merge ∘ s) :=
  Equiv.piCongrRight fun j => finCongr (congrArg List.length (menuEq u b (s j)))

theorem routeEq {u b : ℕ} {s : H → Kind} (k : Keys u b s) :
    route (mergedKeys u b s k) = route k := by
  funext j
  have h {a b : List Paired.Choice} (e : a=b) (i : Fin a.length) :
      b.get (finCongr (congrArg List.length e) i) = a.get i := by subst b;rfl
  exact h (menuEq u b (s j)) (k j)

theorem unionSplit {s : H → Kind} (r : H → Paired.Choice) {A W : Finset H}
    (a : A ⊆ pool s .free) (w : W ⊆ pool s .older) :
    active (merge ∘ s) .free r = A ∪ W ↔ (active s .free r = A ∧ active s .older r = W) := by
  have aa (j) : j ∈ A → s j = .free := fun q => (mem_filter.mp (a q)).2
  have ww (j) : j ∈ W → s j = .older := fun q => (mem_filter.mp (w q)).2
  rw [Finset.ext_iff,Finset.ext_iff,Finset.ext_iff,←forall_and]
  apply forall_congr'
  intro j
  have m := aa j
  have n := ww j
  simp only [active,pool,mem_filter,mem_univ,true_and,Function.comp_apply,mem_union]
  cases e : s j <;> simp [merge,e] at m n ⊢ <;> tauto

theorem matchSector {u b : ℕ} {s : H → Kind} (k : Keys u b s) {A W L : Finset H}
    (a : A ⊆ pool s .free) (w : W ⊆ pool s .older) :
    k ∈ sector u b s A W L ↔ mergedKeys u b s k ∈ sector u b (merge ∘ s) (A ∪ W) ∅ L := by
  have zz : active (merge ∘ s) .older (route k) = ∅ := by
    ext j; simp [active,pool];cases s j <;> simp [merge]
  have hh : active (merge ∘ s) .fresh (route k) = active s .fresh (route k) := by
    ext j; simp [active,pool];cases s j <;> simp [merge]
  simp only [sector,mem_filter,mem_univ,routeEq,zz,hh,unionSplit _ a w,true_and,and_assoc]

theorem mergeLocal {u b : ℕ} {s : H → Kind} {A W L : Finset H}
    (a : A ⊆ pool s .free) (w : W ⊆ pool s .older)
    (G : Table H) (i : ℕ) (d : Fin 4) (plain : spikeW A.card W.card L.card = false) :
    subtotal u b s (fun _ => d) G i A W L =
      subtotal u b (merge ∘ s) (fun _ => d) G i (A ∪ W) ∅ L := by
  unfold subtotal
  apply sum_equiv (mergedKeys u b s) (fun k => matchSector k a w)
  intro k _
  have eq : weight b i (merge ∘ s) G (route k) = weight b i s G (route k) := by
    have e (j) : stepKind (merge (s j)) (route k j) = stepKind (s j) (route k j) := by
      cases s j <;> simp [merge,stepKind,shift]
    simp only [weight,Function.comp_apply,e]
  rw [routeEq,eq,plain,show spikeW (A ∪ W).card (∅ : Finset H).card L.card = false by simp [spikeW]]
  congr 1
  apply prod_congr rfl
  intro j _
  simp only [Function.comp_apply]
  cases s j <;> simp [merge,localCost,normalizedRate]

#print axioms mergeLocal
end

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
