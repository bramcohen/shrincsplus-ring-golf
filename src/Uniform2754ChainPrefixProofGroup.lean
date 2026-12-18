import Uniform2754ChainPrefixProofAge
import Uniform2754ChainPrefixProofPartition
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


variable {b u : ℕ} {g : Fin n → Status} {w : Window}

def group (a t cnt : ℕ) := stack (quoteRate a t 1) (quoteRate a t (budget t)) cnt

theorem groupSafe (a t cnt : ℕ) : Safe (group a t cnt) := by
  have pos (v : ℕ) : 0 ≤ quoteRate a t v := by
    unfold quoteRate
    constructor
    · change (0:ℚ) ≤ if a=2 ∧ t≠2 then 0 else (v:ℚ)/2048
      split <;> positivity
    · change (0:ℚ) ≤ (v:ℚ)/2048
      positivity
  intro x hx
  cases cnt with
  | zero => simp [group,stack] at hx
  | succ n =>
    simp only [group,stack,List.mem_cons,List.mem_replicate] at hx
    rcases hx with rfl | ⟨_,rfl⟩ <;> exact pos _

theorem grouped (hu : Width u) (hb : b<11) (h : Limit4 b g)
    (a t : ℕ) (ha : a=2 ∨ a=3) (ht : t≤2) (cov : coveredBy b g a t)
    (S : Finset (Fin n)) (ages : ∀ i ∈ S, ageAt b (g i)=a ∨ a=3 ∧ ageAt b (g i)=4) :
    Below (S.toList.map (tickets g u b)) (group a t S.card) := by
  have e (i) (hi : i ∈ S) := byAge hu hb h a t ha ht cov i (ages i hi)
  refine pile _ (posRate g u b) S _ _ (fun i hi => (e i hi).1) ?_
  have special (i) (hi : i ∈ S) (f : ¬ tickets g u b i ≤ quoteRate a t 1) :
      ageAt b (g i) = a ∧ badge (g i) = 4 := by
    have s := mt (e i hi).2 f
    have zn := h.2 i
    have r := (legalAge (h.1.1 i)).2
    have y := ages i hi
    omega
  intro i hi f j hj f'
  obtain ⟨ai,bi⟩ := special i hi f
  obtain ⟨aj,bj⟩ := special j hj f'
  exact h.1.2 i j (by omega) (ai.trans aj.symm) (by omega) (bi.trans bj.symm)

theorem quiet (hu : Width u) (hb : b<11) (h : Restrict b g)
    (i : Fin n) (hi : i ∈ young b g) : tickets g u b i ≤ 0 := by
  have c := maxRate hu hb h i false
  have d := maxRate hu hb h i true
  simp only [young,mem_union,atAge,mem_filter,mem_univ,true_and] at hi
  rcases hi with e|e <;> norm_num [e,Paired.gate,enter] at c d <;> exact ⟨c,d⟩

theorem spare (hu : Width u) (hb : b<11) (h : Restrict b g)
    (i : Fin n) (hi : ageAt b (g i)=4) : tickets g u b i ≤ (startRate u b,startRate u b) := by
  have c := maxRate hu hb h i false
  have d := maxRate hu hb h i true
  simp only [hi,Paired.gate,if_true] at c d
  exact ⟨c,d⟩

#print axioms grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
