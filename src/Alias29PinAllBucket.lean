import Alias29PinAllLabels
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8900
variable {H : Type} [Fintype H] [DecidableEq H]
def variants (n : Fin 8 → ℕ) := ∏ i, if n i=0 then 1 else endCount (n i)
def buildPlans (w : Path) (U : Finset H) (r : H → Run) (s : Finset H) (n : Fin 8 → ℕ) :=
  let B := spare U r s
  ((layouts n) ×ˢ (univ : Finset (Index8 n ↪ ↥B))).image fun k =>
    Whole.mk r (labels (injectSpare B k.2) (fromPattern w k.1)) s
theorem planCount (w : Path) (U : Finset H) (r : H → Run) (s : Finset H) (n : Fin 8 → ℕ)
    (e : (spare U r s).card=∑ i,n i) :
    (buildPlans w U r s n).card ≤ variants n * (spare U r s).card.factorial := by
  refine card_image_le.trans ?_
  rw [card_product,card_univ,Fintype.card_embedding_eq,Fintype.card_coe]
  have h : Fintype.card (Index8 n)=(spare U r s).card := by simp [Index8,e,Fintype.card_sigma]
  rw [h,Nat.descFactorial_self]
  exact Nat.mul_le_mul_right _ (layoutBound n)
def shapes8 (R : Ranks H) (U : Finset H) (r : H → Run) (s : Finset H) :=
  (Fintype.piFinset (fun _ : Fin 8 => range ((spare U r s).card+1))).filter fun n =>
    (spare U r s).card=∑ i,n i ∧ (∀ i, n i=0 ↔ paid8 r R i)
def pack8 (w : Path) (R : Ranks H) (U : Finset H) (r : H → Run) (s : Finset H) :=
  (shapes8 R U r s).biUnion (buildPlans w U r s)
theorem bucketCount (w : Path) (R : Ranks H) (U : Finset H) (r : H → Run) (s : Finset H) :
    (pack8 w R U r s).card ≤
      (∑ n ∈ shapes8 R U r s, variants n) * (spare U r s).card.factorial := by
  rw [sum_mul]
  exact card_biUnion_le.trans (sum_le_sum fun n hn => planCount _ _ _ _ _ (mem_filter.mp hn).2.1)
theorem packMem {t : Whole H} {g : H → Status} {w : Path} {R : Ranks H}
    (e : t.possible w R g) : t ∈ pack8 w R t.used t.run t.team := by
  obtain ⟨v,_,_,l,f,lmem,pay,eq,_⟩ := e
  obtain ⟨b,k,y⟩ := identifyLabels v eq
  apply mem_biUnion.mpr
  refine ⟨counts l,mem_filter.mpr ⟨?_,b,pay⟩,?_⟩
  · apply Fintype.mem_piFinset.mpr
    intro i
    rw [mem_range,b]
    exact Nat.lt_succ_of_le (single_le_sum (f:=counts l) (fun _ _ => Nat.zero_le _) (mem_univ i))
  exact mem_image.mpr ⟨(pattern l,k),mem_product.mpr ⟨lmem,mem_univ _⟩,by
    change Whole.mk t.run _ t.team=t
    rw [←y]⟩
#print axioms packMem
#print axioms bucketCount
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
