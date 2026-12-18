import BuildTrial
import FiveColumns
namespace Short2755.Primary.RootGame.CellChoice
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000
namespace Build
open Alt131.Bucket
variable {I J : Type} [Fintype I] [Fintype J] {q : ℕ} {μ : Law I}
    (x : J → I → ℚ) (z : ℚ) (other : I → ℚ)
    (hz : 0 ≤ z) (ho : ∀ i, 0 ≤ other i) (c : FactorialCount μ q) (d : Costs μ)

theorem close (w : Row) (p : ℚ) (α : Law I) (y : I → ℕ) (g : I → ℕ → Fin 5 → ℚ)
    (r : I → ℚ) (nn : ∀ i u j, 0 ≤ g i u j)
    (pay : p ≤ α.ev (fun i => uniform (y i) (g i)))
    (loss : α.ev (fun i => rectangle (g i)) ≤ μ.ev (fun i => rectangle (g i) + 2*d.dead i))
    (cap : ∀ i, rectangle (g i) + 2*d.dead i ≤ upper (trial x z other hz ho c d) w r i)
    (tail : μ.ev r ≤ leftOver q)
    (high : μ.ev other ≤ acc*Cap.U w + Cap.F w)
    (rem : both w spill + 251/1000 + μ.ev (difference x d.early) ≤
      694/1000*(w.second*scale^2)) :
    Assemble.Remaining (trial x z other hz ho c d) p w z x other (difference x d.early) := by
  refine ⟨rfl,rfl,fun _ => min_le_right _ _,high,?_,comparison x d,rem⟩
  exact ⟨0,Columns.mix α y g,fun i => rectangle (g i) + 2*d.dead i,r,
    Columns.nonnegative α y g nn,pay.trans_eq (Columns.original α y g).symm,
    (Columns.padded α y g).le.trans loss,cap,tail⟩
#print axioms close
end Build
end
end Short2755.Primary.RootGame.CellChoice
