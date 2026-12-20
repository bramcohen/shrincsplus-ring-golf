import Uniform2754IncompletePrefixBound
import Uniform2754IncompletePrefixEvent
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Forest
variable {g d : ℤ} {h b c : ℕ}

theorem shapeValid {s : Finset Spot} (pos : 0 < c) (m : s ∈ shapes g h d c b) :
    valid g b (d / size (h-b)) c (-1) 0 true s := by
  obtain ⟨_,card,level,steps⟩ := mem_filter.mp m
  refine ⟨card,fun _ => ?_,steps⟩
  have nonempty : s.Nonempty := card_pos.mp (by omega)
  obtain ⟨z,hz,e⟩ := Finset.exists_mem_eq_sup s nonempty (fun z => z.1+1)
  exact ⟨z,hz,e.symm.trans level⟩

theorem groupBill (R : Roots) (q t L c b r : ℕ) (pos : 0 < c) :
    ∑ s ∈ group q t L c b, spotMarks R s r ≤
      replay L b ((gapLimit q (t+11+Secondary.height t L) : ℤ) /
        size (Secondary.height t L-b)) (fun z => labelPrice R r z.1) c (-1) 0 true r := by
  simp only [coeffMarks]
  exact bound (fun _ => by unfold labelPrice; positivity)
    (fun _ m => shapeValid pos m) r

#print axioms groupBill
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
