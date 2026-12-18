import PulseKernel
namespace Short2755.Primary.Trio.Track.Price
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 2000
attribute [local irreducible] edge Joint.read wire lowPos lastBit

def hot (p a b : ℕ) : Prop :=
  (p=0 ∧ a=1 ∧ b=0) ∨ (p=2048 ∧ a=0 ∧ b=1)
instance (p a b : ℕ) : Decidable (hot p a b) := by unfold hot;infer_instance
def limit (p a b u : ℕ) :=
  if p=1024 then if u=p then 2 else 0 else if hot p a b ∨ u=p then 1 else 0

def nextAt (p a d : ℕ) : ℕ := ((p:ℤ)+(1-2*(a:ℤ))*d)%2049 |>.toNat

theorem finiteCap (p : ℕ) (hp : p=0 ∨ p=2048 ∨ p=1024) (a b : Fin 2) (d : Fin 3) :
    let u := nextAt p a d
    (area (u*2) 2 ((2*p+b.val)%2049+2304)).card ≤ limit p a b u := by
  rcases hp with rfl|rfl|rfl <;>
    fin_cases a <;> fin_cases b <;> fin_cases d <;> decide +kernel

end
end Short2755.Primary.Trio.Track.Price
