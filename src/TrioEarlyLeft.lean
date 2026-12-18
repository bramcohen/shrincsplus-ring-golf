import TrioEarlyFit
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Early
def lRates : Rates := ⟨32/2048,1,64/2048,32/2048,2/2048,3/2048⟩
def lMain (z u : ℕ) := u ∈ leftSet z
def lAlt (z u : ℕ) := toss u ∈ leftSet z
def lNext (u v : ℕ) := close (toss u) v
theorem leftExclusive (z u : ℕ) (h : u<2048) (a : lMain z u) (b : lAlt z u) : False := by
  have ht : toss u < 2048 := by unfold toss; omega
  obtain ⟨t,ha,ea⟩ := mem_image.mp a
  obtain ⟨w,hb,eb⟩ := mem_image.mp b
  have fa := leftFact z t u (mem_range.mp ha) (ea.trans (Nat.mod_eq_of_lt (by omega : u<2049)).symm)
  have fb := leftFact z w (toss u) (mem_range.mp hb) (eb.trans (Nat.mod_eq_of_lt (by omega : toss u<2049)).symm)
  simp only [mem_range] at ha hb
  clear ea eb
  have delta : toss u=u+1 ∨ toss u+1=u := by unfold toss; omega
  rcases delta with e|e <;> omega
variable {q : ℕ} (S : Finset (Fin q)) (o : Fin q → ℕ)
def front (j : Fin q) (d : Draw) := if j ∈ S then d.val else o j
def leftPool (z : ℕ) := model lRates (front S o) (lMain z) (lAlt z) lNext
theorem leftFits (z : ℕ) : Fits S lRates (leftPool S o z) := by
  have ls : (leftSet z).card ≤ 32 := card_image_le.trans (card_range _).le
  have ti : Function.Injective (fun d : Draw => toss d.val) := fun _ _ e => Fin.ext (tossInj e)
  have m (j) (hj : j ∈ S) :
      umean Draw (fun d => flag (lMain z (front S o j d))) ≤ lRates.p := by
    apply (atomImage Fin.val (leftSet z) Fin.val_injective _ fun d h => by
      simpa only [front,lMain,if_pos hj] using h).trans
    exact div_le_div_of_nonneg_right (by exact_mod_cast ls) (by norm_num)
  have t (j) (hj : j ∈ S) :
      umean Draw (fun d => flag (lAlt z (front S o j d))) ≤ lRates.alt := by
    apply (atomImage _ (leftSet z) ti _ fun d h => by
      simpa only [front,lAlt,if_pos hj] using h).trans
    exact div_le_div_of_nonneg_right (by exact_mod_cast ls) (by norm_num)
  apply modelFit S lRates (front S o) (lMain z) (lAlt z) lNext
    (by constructor <;> norm_num [lRates]) (Or.inl rfl) _ m _ t
  · intro j hj v
    apply (atomImage _ (leftSet z ∩ tri v) ti _ ?_).trans
    · exact div_le_div_of_nonneg_right (by exact_mod_cast leftTwo z v) (by norm_num)
    intro d h
    rw [front,if_pos hj] at h
    have a : toss d.val<2049 := by have := d.isLt; unfold toss; omega
    have b := (triMem _ _).mp h.2
    rw [Nat.mod_eq_of_lt a] at b
    exact mem_inter.mpr ⟨h.1,b⟩
  · intro k hk u
    apply (atomImage Fin.val (tri (toss u)) Fin.val_injective _ ?_).trans
    · exact div_le_div_of_nonneg_right (by exact_mod_cast triSize (toss u)) (by norm_num)
    intro d h
    rw [front,if_pos hk] at h
    have b := (triMem _ _).mp (triSymm _ _ h)
    rw [Nat.mod_eq_of_lt (by have := d.isLt; omega : d.val<2049)] at b
    exact b
  · intro j hj d _
    rw [front,if_pos hj]
    exact leftExclusive _ _ d.isLt
  · intro j hj
    simp only [show lRates.m=1 by rfl,one_mul]
    apply (umean_mono fun d => flagOr _ _).trans
    rw [umean_add]
    exact (add_le_add (m j hj) (t j hj)).trans (by norm_num [lRates])
#print axioms leftFits
end Early
end Window
end
end Short2755.Primary.TrioCross
