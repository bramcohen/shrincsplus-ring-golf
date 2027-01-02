import LowerFoldRoute
import VerificationFoldPairs

/-! Relate the machine's left endpoint and the padding test to the
verifier's pair table. The step register increases from zero while
the schedule is indexed by decreasing depth. -/
namespace Alias29.U2752.LowerFold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer (image)
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

open Uniform2752.CountScreen (layer)

def row (l : Layer) := layer (LowerLeaf.layer l)
def slot (l : Layer) (i k : Nat) := (row l).schedule (Fin.ofNat 9 i) (rounds l - 1 - k)
def firstIndex (l : Layer) (i k : Nat) := VerifyChains.Fold.left (row l) (slot l i k)
def choice (l : Layer) (i k : Nat) := choose l (w (plain l+i)) (w k)
def padded (l : Layer) (j : Nat) := variant l false (decide (j = 12))

def Matches (l : Layer) (i k : Nat) : Prop :=
  let c := choice l i k
  let p := slot l i k
  let j := firstIndex l i k
  c.pos = w j ∧ c.steps ≤ 25 ∧ c.cycles ≤ 28 ∧
    j < plain l + i ∧ (padded l j = false → j+1 < plain l + i) ∧
    (padded l j = true ↔ p < (row l).pairs ∧ (row l).plain ≤ 2*p + 1)

set_option maxHeartbeats 5000000 in
private theorem even : ∀ i : Fin 9, ∀ k : Fin 53, Matches .ht0 i.val k.val := by
  unfold Matches
  decide +kernel

set_option maxHeartbeats 5000000 in
private theorem odd : ∀ i : Fin 9, ∀ k : Fin 42, Matches .ht1 i.val k.val := by
  unfold Matches
  decide +kernel

theorem selected {l : Layer} {i k : Nat} (hi : i < 9) (hk : k < rounds l) :
    Matches l i k := by
  cases l
  case ht1 => exact odd ⟨i,hi⟩ ⟨k,hk⟩
  all_goals exact even ⟨i,hi⟩ ⟨k,hk⟩

def loadSteps (l : Layer) (j : Nat) :=
  if padded l j then 14 else leftLen l + rightLen l
def steps (l : Layer) (i k : Nat) := (choice l i k).steps + loadSteps l (firstIndex l i k)
def cycles (l : Layer) (i k : Nat) := (choice l i k).cycles + (loadSteps l (firstIndex l i k) + 3)

theorem cost {l : Layer} {i k : Nat} (hi : i < 9) (hk : k < rounds l) :
    steps l i k ≤ 45 ∧ cycles l i k ≤ 51 := by
  obtain ⟨_,hs,hc,_⟩ := selected hi hk
  have size : leftLen l + rightLen l ≤ 20 := by cases l <;> decide
  unfold steps cycles loadSteps
  split <;> omega

end Alias29.U2752.LowerFold
