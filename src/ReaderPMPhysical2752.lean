import ReaderPMGrid2752
import ReaderPMQuarter2752

/-! ReaderPM2752. Quarter-tuple marginal on all completed copies. -/
namespace Uniform2752.Reader.PM
open ShrincsGolf Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

variable {D : Finset Query} {Z B K W : Type}
    [Fintype Z] [Fintype B] [Fintype K] [Fintype W]
    {C : B → Type} [∀ b, Fintype (C b)] [∀ b, Nonempty (C b)]
    {R : B → K → Type} [∀ b k, Fintype (R b k)]
    (a : ∀ b k, W ≃ C b × R b k) (F : ∀ b, K → Equiv.Perm (C b))
    (ψ : ∀ b, Tab D ≃ K × C b)
    (sd : B → BitVec 128) (cover : ∀ b i, request (sd b) i ∈ D) (r : B → RawTable)
    (index : Z ≃ B × K × W)
    (book : ∀ u, isQuarter u → ringQuery u ∈ D)
    (p : P) (deep : B → Tab D → Zeros p)

def destination (z : Z) : Tab D :=
  grid a F ψ sd cover r (index z).1 (index z).2.1 (index z).2.2

def retained (z : Z) :=
  retain book p deep (index z).1 (destination a F ψ sd cover r index z)

def values (z : Z) :=
  tupleValue book p deep (index z).1 (destination a F ψ sd cover r index z)


theorem physical_pm (t : B × Zeros p × Tab D) (g : (Nonces p → BitVec 256) → ℚ) :
    (∑ z ∈ univ.filter (fun z => (retained a F ψ sd cover r index book p deep) z = t), g ((values a F ψ sd cover r index book p deep) z)) =
      ((univ.filter (fun z => (retained a F ψ sd cover r index book p deep) z = t ∧ (values a F ψ sd cover r index book p deep) z = 0)).card : ℚ) * ∑ x, g x :=
  grid_pm a F ψ sd cover r (packets p t.2.1) (fun j => book _ (valid_packet p t.2.1 j))
    (fun b f => retain book p deep b f = t) (stable book p deep t)
    index (fun z => (retained a F ψ sd cover r index book p deep) z = t) (values a F ψ sd cover r index book p deep) (fun _ => Iff.rfl)
    (fun _ h => recorded book p deep t _ _ h) g

#print axioms physical_pm
end
end Uniform2752.Reader.PM
