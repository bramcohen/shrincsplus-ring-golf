import Uniform2754ChainRepairTariff
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

variable {A U K : Finset (Fin n)} {q z : ℕ} {E O : ℕ → ℕ → ℚ}
    {P : Ask} {G : Supply}

def acceptTotals (n : ℕ) (G : Supply) (O : ℕ → ℕ → ℚ) :=
  ∀ N≤n,∀ k≤N,(∑ d∈range (N-k+1),((N-k).choose d:ℚ)*G N k d) ≤ O k (N-k)

theorem noStarts (a : ¬ K⊆A) (q z s N : ℕ) (Y : Wide.Repair.Offer (Fin n)) (E : ℕ → ℕ → ℚ) :
    docketPrice q z s N K E (A,Y)=0 := by
  have em : incomingRuns A K=∅ := by
    apply eq_empty_of_forall_notMem
    intro r h
    obtain ⟨m,rfl⟩ := mem_filter.mp h
    exact a (bothTraced m).1
  rw [tenderPrice]
  simp [em,avg]

theorem groupAsks (h : acceptsAsks q z n s E P) (g : acceptsRuns n s P G)
    (D : Finset (Docket n)) (u : ∀ x∈D,x.1 ∪ marksOf x.2 ⊆ U)
    (t : K ⊆ U) (X : Finset (Fin n)) (m : X∈(U \ K).powerset)
    (same : ∀ x∈D,x.1=K ∪ X) :
    (∑ x∈D,docketPrice q z s U.card K E x) ≤ G U.card K.card X.card := by
  have b := mem_powerset.mp m
  have a : K ∪ X ⊆ U := union_subset t (b.trans sdiff_subset)
  have inj : Set.InjOn (fun x : Docket n => x.2) ↑D := by
    intro i r j p e
    exact Prod.ext ((same _ r).trans (same _ p).symm) e
  have y : ∀ Y∈D.image Prod.snd,marksOf Y⊆U := by
    intro Y j
    obtain ⟨x,w,rfl⟩ := mem_image.mp j
    exact subset_union_right.trans (u x w)
  have p := (tenderBound (K:=K) h _ a y).trans (g U _ K subset_union_left a)
  rw [sum_image inj,card_union_of_disjoint (disjoint_sdiff.mono_right b),Nat.add_sub_cancel_left] at p
  refine le_trans (le_of_eq ?_) p
  exact sum_congr rfl fun x r => congrArg (docketPrice q z s U.card K E) (Prod.ext (same _ r) rfl)

theorem setTotals (m : acceptTotals n G O) (h : K ⊆ U) :
    (∑ X∈(U \ K).powerset,G U.card K.card X.card) ≤ terminalFee U K O := by
  rw [terminalFee,if_pos h,sum_powerset,card_sdiff_of_subset h]
  refine le_trans (le_of_eq ?_) (m _ (by simpa using card_le_univ U) _ (card_le_card h))
  refine sum_congr rfl fun d _ => ?_
  calc
    _ = ∑ _X∈(U \ K).powersetCard d,G U.card K.card d :=
      sum_congr rfl fun X x => by rw [(mem_powersetCard.mp x).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard,card_sdiff_of_subset h]

theorem allAsks (h : acceptsAsks q z n s E P) (g : acceptsRuns n s P G)
    (m : acceptTotals n G O) : ready q z n s E O := by
  intro U K D u
  by_cases sub : K ⊆ U
  · let B := D.filter (fun x => K⊆x.1)
    have e : (∑ x∈D,docketPrice q z s U.card K E x) = ∑ x∈B,docketPrice q z s U.card K E x := by
      apply Eq.symm
      refine sum_subset (filter_subset _ _) ?_
      intro x l j
      exact noStarts (fun b => j (mem_filter.mpr ⟨l,b⟩)) _ _ _ _ _ _
    have map : ∀ x∈B,x.1 \ K ∈ (U \ K).powerset := by
      intro x b
      have z : x.1 ⊆ U := subset_union_left.trans (u _ (mem_filter.mp b).1)
      exact mem_powerset.mpr (fun i r => mem_sdiff.mpr ⟨z (mem_sdiff.mp r).1,(mem_sdiff.mp r).2⟩)
    rw [e,←sum_fiberwise_of_maps_to map]
    refine le_trans ?_ (setTotals m sub)
    refine sum_le_sum fun X a => groupAsks h g _
      (fun x r => u x (mem_filter.mp (mem_filter.mp r).1).1) sub _ a ?_
    intro x r
    obtain ⟨y,e⟩ := mem_filter.mp r
    rw [←e,union_sdiff_of_subset (mem_filter.mp y).2]
  rw [terminalFee,if_neg sub]
  apply le_of_eq
  refine sum_eq_zero fun x y => noStarts ?_ _ _ _ _ _ _
  exact fun b => sub (b.trans (subset_union_left.trans (u x y)))

theorem singleBlock (c : covers n E) (h : acceptsAsks q z n s E P) (g : acceptsRuns n s P G)
    (m : acceptTotals n G O) : fixed q z n s E O := fixedReady c (allAsks h g m)
#print axioms singleBlock
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

