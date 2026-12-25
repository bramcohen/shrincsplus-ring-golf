import Uniform2754ChainServiceNewStopped
import Uniform2753Installed
import Alias29PortGeo

namespace Uniform2753.Service.Fee.Ordinary
open Uniform2753.Bridge Uniform2753.Bridge.Tree
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section

/-- Uniform label cost before any rounded or distributional correction. -/
def step (z : ℝ) (m C : ℕ) (A B : ℕ → ℝ) (T : ℕ) : ℝ :=
  match m with
  | 0 => 0
  | b+1 => 𝔼 h : Tape C (Fin (b+1)), G z A B (reach h T)

/-- The parent's stopped step has paid the first call of each tip. -/
inductive Levels (z : ℝ) (wt : ℕ) : Shape → (ℕ → ℝ) → Prop where
  | tip {n : ℕ} {P : ℕ → ℝ}
      (cost : ∀ T ≤ n, z^((wt-1)*T) ≤ P T) :
      Levels z wt (.leaf n) P
  | join {m C n : ℕ} {a b : Shape} {A B P : ℕ → ℝ}
      (left : Levels z wt a A) (right : Levels z wt b B)
      (cost : ∀ T ≤ n, step z m C A B T ≤ P T) :
      Levels z wt (.join m C n a b) P

inductive Last (z : ℝ) (wt : ℕ) (p : ℝ) (price : ℝ) : Shape → Prop where
  | root {m C n : ℕ} {a b : Shape} {A B : ℕ → ℝ}
      (left : Levels z wt a A) (right : Levels z wt b B)
      (cost : geo p n (fun T => z^T * step z m C A B T) ≤ price) :
      Last z wt p price (.join m C n a b)

def weight (i : Fin 3) := if i.val = 0 then 1 else 2

def Paid (z : ℝ) (i : Fin 3) (price : ℝ) : Prop :=
  Last z (weight i) (chance (i.val+1) : ℝ) price (layout i)

end
end Uniform2753.Service.Fee.Ordinary
