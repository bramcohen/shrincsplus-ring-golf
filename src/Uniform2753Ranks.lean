import Uniform2753Counts
import Uniform2753Gate
namespace Uniform2753.Fold.Row
open Uniform2753.Bridge Finset BigOperators
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem contained (r : Row) : r.goodWords ⊆ r.totalWords := by
  intro w hw
  have ha := (r.mem_good w).mp hw
  exact mem_filter.mpr ⟨(mem_filter.mp hw).1,ha.1.2⟩

variable (i : Fin 4)
abbrev Ranking := ↥(chosen i).totalWords ≃ Fin (newNX i.val)
def ranking : Ranking i :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,(counts i).1])

def rankOf (e : Ranking i) (w : ↥(chosen i).goodWords) : ℕ :=
  (e ⟨w.val, (chosen i).contained w.property⟩).val

theorem rankInj (e : Ranking i) : Function.Injective (rankOf i e) := by
  intro a b h
  exact Subtype.ext (congrArg (fun w : ↥(chosen i).totalWords => w.val) (e.injective (Fin.ext h)))

def makeRanks (e : Ranking i) (t : ℕ) (ht : t < newCT i.val) : Ranks i.val where
  carry := t
  ranks := univ.image (rankOf i e)
  fits := ht
  inside := by
    intro n hn
    obtain ⟨w,_,rfl⟩ := mem_image.mp hn
    exact (e ⟨w.val,(chosen i).contained w.property⟩).isLt
  size := by
    rw [card_image_of_injective _ (rankInj i e),card_univ,Fintype.card_coe,(counts i).2]

theorem rankAllowed (e : Ranking i) (t : ℕ) (ht : t < newCT i.val)
    (w : ↥(chosen i).totalWords) :
    (e w).val ∈ (makeRanks i e t ht).ranks ↔ (chosen i).Admissible ((chosen i).vec w.val) := by
  rw [←mem_good]
  change (e w).val ∈ univ.image (rankOf i e) ↔ _
  constructor
  · intro h
    obtain ⟨v,_,hv⟩ := mem_image.mp h
    have he : (⟨v.val,(chosen i).contained v.property⟩ : ↥(chosen i).totalWords) = w :=
      e.injective (Fin.ext hv)
    rw [←he]
    exact v.property
  · intro h
    exact mem_image.mpr ⟨⟨w.val,h⟩,mem_univ _,rfl⟩

theorem scanPrices (e : Ranking i) (t : ℕ) (ht : t < newCT i.val)
    {ι : Type} [Fintype ι] [DecidableEq ι] (L : List ι)
    (hd : L.Nodup) (len : L.length = offers i.val) :
    (loss i.val : ℝ) + (𝔼 f, Alias29.SearchCost.failT
      (good (makeRanks i e t ht)) (raw (makeRanks i e t ht)) L 14 f) ≤ (Alt131.pL i.val : ℝ) :=
  scan (makeRanks i e t ht) i.isLt L hd len
#print axioms rankAllowed
#print axioms scanPrices
end
end Uniform2753.Fold.Row
