import Uniform2754ChainPrefixProofEnvelope
import Uniform2754ChainPrefixProofShift
import Uniform2754ChainPrefixProofTail
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Coarse
variable {b u : ℕ} {g : Fin n → Status} {w : Window}

def fromCut (cut : ℕ) (F : ℕ → ℕ → ℚ) (a l : ℕ) :=
  if a+l < cut then 0 else F a l

theorem splitPrice (hu : Width u) (hb : b<11) (h : Tracks b g w)
    (r : ℕ) (lo : w.x+w.y+w.z ≤ r) (hi : r ≤ n-w.k)
    (cut : ℕ) (F G : ℕ → ℕ → ℚ)
    (nn : ∀ i j,0 ≤ F i j) (cap : ∀ i j, cut ≤ i+j → F i j ≤ G i j) :
    (∑ p : Pick (Fin n), weight g u b p * F (load p false) (load p true)) ≤
      schedule (Fine.grid n u b w) (stopAt cut F) 0 0 +
      schedule (grid n u b w.k r) (fromCut cut G) 0 0 := by
  have nn1 (i j) : 0 ≤ stopAt cut F i j := by unfold stopAt;split;exact nn ..;exact le_rfl
  have nn2 (i j) : 0 ≤ fromCut cut G i j := by
    unfold fromCut
    split
    · exact le_rfl
    exact (nn i j).trans (cap i j (by omega))
  refine le_trans ?_ (add_le_add (Fine.gridBound hu hb h _ nn1 0 0)
    (envelope hu hb h r lo hi _ nn2 0 0))
  rw [objective,←runAdd]
  have s : Safe (plan g u b) := by
    rw [plan,List.ofFn_eq_map]
    exact safeMap _ (posRate g u b) _
  refine runMono s nn ?_ 0 0
  intro i j
  simp only [stopAt,fromCut]
  split
  · simp
  simpa using cap i j (by omega)

theorem moveBound (w : Window) (n a i t r : ℕ)
    (p : w.x+w.y+w.z ≤ r) (l : i ≤ a) (u : a+w.x ≤ n) :
    let w' := Mixed.move w n a i t
    w'.x+w'.y+w'.z ≤ min (n-i) (r+a-i) := by
  simp only [Mixed.move]
  omega
#print axioms splitPrice
end Mixed.Coarse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
