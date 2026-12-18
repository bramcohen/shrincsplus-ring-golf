import Uniform2754ChainRepairGapClipEstimate
import Uniform2754ChainRepairGapPoolLinear
import Uniform2754ChainRepairGapLoadCells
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


namespace Forest
open Paired.Forest
def kept (n j : ℕ) := univ.filter fun i => ¬ omitted n j i

def pooledLine (k : Fin 3) (n j : ℕ) (q : ℚ) :=
  ∃ (b : Fin 11) (c : ℕ), j=4*b.val+c ∧ c<4 ∧
    ∃ (hj : 4*b.val+c<26) (V : Fin 63 → Tier → ℚ) (Q : ℕ → Paired.Scalar)
      (D : ℕ → ℚ) (cut : ℕ),
      (∀ i ∈ kept n j,∀ s,0 ≤ V i s) ∧
      (∀ i ∈ kept n j,∃ (w : WindowPlan (4*b.val+c) i) (hw : w.depth ≤ 11),
        ∀ s,Tier.ok n s → Menu n k hj w hw (b.val+1)
          (forecast n k (4*b.val+c) s) (V i s)) ∧
      Single.Estimate n (Event.width k) cut b c
        (fun g r => ∑ i ∈ kept n j,V i (grouping n c g r)) Q D ∧
      commonPrice k n * (Load.unitCap k * Paired.starting (Event.width k) n false (Q 0)) ≤ q

theorem pooledLine.bound (lo : 29 ≤ n) (hi : n ≤ 73)
    {q : ℚ} {j : ℕ} (h : pooledLine k n j q) :
    commonPrice k n * (∑ i,occurrenceCost (lengthEvent j i) k n) ≤ q := by
  obtain ⟨b,c,rfl,hc,hj,V,Q,D,cut,nn,e,x,z⟩ := h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by unfold commonPrice Load.common; positivity)) z
  let S := kept n (4*b.val+c)
  rw [←sum_subset (subset_univ S) (fun i _ h => absent (by simpa [S,kept] using h))]
  have hu : Width (Event.width k) := by unfold Width;fin_cases k <;> decide +kernel
  refine Single.poolPrice (lengthEvent _) S
    (fun i g r => V i (grouping n c (Single.summary b.val g) r)) (by omega) hc
    (fun _ _ _ _ h => h.1.1.1) (fun i h _ _ => nn i h _) ?_ Q (x.toWord hu hi hc)
  intro i h
  obtain ⟨w,hw,t⟩ := e i h
  exact menuPaid lo hi hj hc w hw (V i) t
#print axioms pooledLine.bound
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

