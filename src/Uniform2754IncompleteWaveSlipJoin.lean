import Uniform2754IncompleteWaveSlipCell
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
namespace Scheme

def priced (n : ℕ) (S : Scheme) :=
  ∀ (A E F : Finset (Fin n)) (l : ℕ),
    ∑ z ∈ S.slips A, z.cell E F l ≤ S.cost testFee E F l

theorem pivot (s : Slip n) (ok : s.separate) (v : ℕ → Scheme)
    (X Y E F : Finset (Fin n)) (l r : ℕ) :
    s.cell X Y r * (v s.names.card).cost testFee E F l =
      s.cell X Y r * (v (X.card+Y.card)).cost testFee E F l := by
  unfold Slip.cell
  split
  next h => rw [Slip.sizeParts ok,h.1,h.2]
  simp

theorem pricedJoin {u : Scheme} {v : ℕ → Scheme}
    (one : priced n u) (two : ∀ j, priced n (v j)) : priced n (.join u v) := by
  intro A E F l
  let D := (u.slips A).sigma fun s => (v s.names.card).slips (A \ s.names)
  rw [slips,sum_image Slip.packInj.injOn,cost]
  have dis (z : Σ _ : Slip n, Slip n) (hz : z ∈ D) : Disjoint z.1.names z.2.names :=
    disjoint_sdiff.mono_right (available (mem_sigma.mp hz).2).1
  refine le_trans (sum_le_sum fun z hz => Slip.pairCell z.1 z.2 (dis z hz) E F l) ?_
  rw [sum_comm]
  refine sum_le_sum fun X _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun Y _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun r _ => ?_
  rw [sum_sigma]
  refine le_trans ?_ (mul_le_mul' (one A X Y r) le_rfl)
  rw [sum_mul]
  apply sum_le_sum
  intro s hs
  change (∑ t ∈ (v s.names.card).slips (A \ s.names),
    s.cell X Y r * t.cell (E \ X) (F \ Y) (l-r)) ≤ _
  rw [←mul_sum,←pivot s (available hs).2 v]
  exact mul_le_mul' le_rfl (two _ _ _ _ _)

#print axioms pricedJoin
end Scheme
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
