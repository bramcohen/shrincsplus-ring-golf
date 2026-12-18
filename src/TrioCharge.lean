import TrioCross
import TrioDiagonal

namespace Short2755.Primary.TrioCross
open Shared Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open Grid.Join.CoverageSplit.Ledger.Terminal.Rank
open _root_.Short2755.Primary.Grid.Join.Measure
open Trio (Phys dest direct trimmed)
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
variable (i : Fin 31) (B : Fin (load i) → Rank.Path) (R : Matrix (load i))

def mixed := bill (dest i) (trimmed i B R) (kernel i B)
def lost := ∑ p, (Trio.full i B R p - Trio.direct i B R p) * m i B (dest i p)

theorem missed (hi : layer i = 0) :
    umean (Light.Guards i) (fun a => observed i B (R,a) -
       ∑ p, Trio.part i B R p a (Trio.direct i B R)) = lost i B R := by
  have e (a : Light.Guards i) : observed i B (R,a) -
      ∑ p, Trio.part i B R p a (Trio.direct i B R) =
      ∑ p, (Trio.full i B R p - Trio.direct i B R p) *
        gateFraction i (affix B R) a (dest i p) := by
    rw [Trio.whole i B R a hi,←sum_sub_distrib]
    simp only [Trio.part,sub_mul]
  simp only [e,umean_sum,umean_mul_left,Light.gateMean,mom,lost]

theorem guard (hi : layer i = 0) :
    umean (Light.Guards i) (fun a => price (observed i B (R,a))) ≤
    Trio.diagCost i B R + mixed i B R + lost i B R := by
  apply RootSize.residual (fun a => observed i B (R,a))
    (fun a p => Trio.part i B R p a (Trio.direct i B R))
    (fun a p => Trio.part i B R p a (trimmed i B R))
  · exact fun a => Trio.retain i B R a hi
  · intro a p
    exact mul_le_mul_of_nonneg_right (Trio.trimLE i B R p)
      (umean_nonneg fun g => by unfold gateScore; split <;> norm_num)
  · exact Trio.diagBound i B R
  · exact billed i B R (dest i) (trimmed i B R) (Trio.trimNN i B R)
  · exact (missed i B R hi).le

def amount (f : (Fin (load i) → Rank.Path) → Matrix (load i) → ℚ) :=
  Cells.weight Windows.G i * umean (Fin (load i) → Rank.Path)
     (fun B => umean (Matrix (load i)) (f B))

theorem fullCharge (hi : layer i = 0) :
    ActiveCert.cell i price ≤
    amount i (Trio.diagCost i) + amount i (mixed i) + amount i (lost i) := by
  unfold ActiveCert.cell amount
  rw [byRoute,←mul_add,←mul_add,←umean_add,←umean_add]
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
  apply umean_mono
  intro v
  rw [umean_prod,←umean_add,←umean_add]
  exact umean_mono fun r => guard i v r hi
#print axioms fullCharge
end
end Short2755.Primary.TrioCross
