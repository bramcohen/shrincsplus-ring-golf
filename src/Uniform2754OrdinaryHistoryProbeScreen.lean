import Uniform2754OrdinaryHistoryProbeLoss
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


structure Screen (j : ℕ) where
  U : Bool → Finset Probe
  need : ∀ b,∀ q ∈ U b,selected j b q

variable (k : Fin 3) (j : ℕ) (r : Ticket) (s : Screen j)
def screened : Ledger k j r Claims where
  tag x y := x=y
  empty := fun _ => False
  seed := rfl
  quote n x := if j<44 then probeProjected k j r s.U n x else 0
  stop := by
    rintro x _ rfl
    split
    · rename_i hj
      have e := solveProjection k j r s.U hj s.need 0 x
      rw [billFrom,atZero] at e
      exact e
    rename_i h
    rw [Masks.ind,if_neg (fun e => h e.1)]
  add := by
    rintro n x _ rfl
    refine ⟨fun a => combineProbe x (probe k j r a),fun _ => rfl,?_⟩
    by_cases h : j<44
    · simp only [if_pos h,probeProjected]
      rw [avgSeries]
      exact le_of_eq (sum_congr rfl fun b _ => (advance _ _ _ _ _ _ _).symm)
    simp only [if_neg h,avgConst]
    exact le_rfl

theorem screenStart (n : ℕ) (hj : j<44) :
    (screened k j r s).quote n (screened k j r s).empty =
      ∑ b,probeSweep k j r b n (s.U b) := by
  simp [screened,hj,probeProjected,unpaid]

def screenBook (S : ∀ (_ : Fin 3) (j : ℕ) (_ : Ticket),Screen j) : Ledgers Claims :=
  fun k j r => screened k j r (S k j r)

#print axioms screened
#print axioms screenStart
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
