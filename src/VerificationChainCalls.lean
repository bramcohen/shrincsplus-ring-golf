import VerificationChainSim
import VerificationChainCounts
import VerificationAcross

/-! §3.4. Apply whole-call simulations to decoded digits. A `SimRun`
is continuation-based. The verifier cost path here requires a suffix
simulation from the return to the caller through exit. -/

namespace Alias29.U2752.VerifyChains.Whole
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base
open VerifyPlan (candidate)
open Uniform2752.CountScreen (layer unrank unrank_ok newNX geometry)
set_option autoImplicit false

variable {im : Image} {s : MachineState} {Y Z : Type} {m b o k p q : Nat}

/-- A suffix can use further HASH calls and end in success or failure.
Its bounds must hold for every sufficiently large instruction budget. -/
def Terminal (im : Image) (s : MachineState) (ideal : OracleComp HashSpec Y)
    (minSteps blocks ordinary : Nat) :=
  ∀ fuel, minSteps ≤ fuel →
    ExecSim (fun e _ _ _ => e.exit ≠ .unfinished ∧ e.compressions ≤ blocks ∧ e.residual ≤ ordinary)
      (execute im fuel s) ideal

theorem Terminal.halt (op : fetch im s = some (.base .ECALL)) (mode : s.getReg .x5 = 1#64)
    (a : Y) : Terminal im s (pure a) 1 0 1 := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ n =>
    rw [execute_halt n op mode]
    exact .pure ⟨by split <;> simp, le_rfl, le_rfl⟩

/-- Continue at the actual return state. Preserve the split between
ordinary cycles and the oracle charge when paying for the prefix. -/
theorem finish {ideal : OracleComp HashSpec Y} {rest : Y → OracleComp HashSpec Z}
    {post : Y → MachineState → Prop}
    (run : SimRun im s ideal m (fun t a c => post a t ∧ Bill b o c))
    (tail : ∀ t a, post a t → Terminal im t (rest a) k p q) :
    Terminal im s (ideal >>= rest) (m+k) (b+p) (o+q) := by
  intro fuel hf
  apply run fuel (by omega) rest
  intro t a c hp hc
  obtain ⟨⟨ok, cycles, blocks, _⟩, _⟩ := hp
  refine (tail t a ok (fuel-c.steps) (by omega)).conseq ?_
  rintro e z d calls ⟨done, limit, bound⟩
  refine ⟨done, ?_, ?_⟩
  · change c.blocks + e.compressions ≤ b+p
    omega
  · unfold Execution.residual at bound ⊢
    simp only [Execution.charge, Nat.mul_add, blocks]
    omega

/-- Recover an all-input cost path at any fixed hash by running with
enough fuel to observe the exit. -/
theorem Terminal.across {ideal : OracleComp HashSpec Y}
    (run : Terminal im s ideal m b o) (h : Hash) :
    VerifyStages.Across im h s b o := by
  obtain ⟨done, blocks, ordinary⟩ := (run m le_rfl).eval h
  exact .done (FixedSegment.of_finished m done) blocks ordinary

abbrev count (i : Fin 4) := (layer i.val).plain + 9

/-- The caller supplies the chain ideal, the next accumulator value
and the instructions establishing the call contract for each digit.
Only the in-range rank is used. There is no signer screening premise. -/
structure Calls (im : Image) (i : Fin 4) (r : Nat) (X : Nat → Type) (Y : Type) where
  inv : (j : Nat) → X j → MachineState → Prop
  fee : Fin (count i) → Nat
  body : (j : Fin (count i)) → X j.val → Nat → Nat → OracleComp HashSpec Y
  save : (j : Fin (count i)) → X j.val → Y → X (j.val+1)
  call : let w := layer i.val
         let d := unrank w r
         ∀ j x s, inv j.val x s → w.start d j + d j < 128 →
           Call im s (body j x (w.start d j) (d j)) (save j x) (inv (j.val+1)) (d j) (fee j)

variable {i : Fin 4} {r : Nat} {X : Nat → Type}

def Calls.ideal (c : Calls im i r X Y) (x : X 0) :=
  let w := layer i.val
  let d := unrank w r
  fold (count i) X (fun j a => c.save j a <$> c.body j a (w.start d j) (d j)) x

def layerBound (i : Fin 4) (rate : Nat) := 26*(21+i.val%2) + rate*candidate.digits i

theorem Calls.sim (c : Calls im i r X Y) (hr : r < newNX i.val) {x : X 0} (entry : c.inv 0 x s) :
    SimRun im s (c.ideal x) (layerBound i 19 + ∑ j, c.fee j)
      (fun t a cost => c.inv (count i) a t ∧ Bill (candidate.digits i)
        (layerBound i 21 + ∑ j, c.fee j) cost) := by
  let d := unrank (layer i.val) r
  have total : (∑ j, d j) = candidate.digits i := (unrank_ok i.isLt hr).2.1.trans (totals i)
  have len : 26 * count i = 26 * (21+i.val%2) := congrArg (26 * ·) (geometry.2.1 i.val i.isLt)
  have result := vector (im := im) (n := count i) c.inv d c.fee
    (fun j a => c.save j a <$> c.body j a ((layer i.val).start d j) (d j))
    (fun j a t ht => (c.call j a t ht (endpoint hr j).2).run) x s entry
  rw [total, len] at result
  exact result

/-- Pay every caller instruction in addition to the chain allowances.
The suffix must include all work after the last call through exit. -/
theorem Calls.across (c : Calls im i r X Y) (hr : r < newNX i.val) {x : X 0}
    (entry : c.inv 0 x s) {rest : X (count i) → OracleComp HashSpec Z}
    (tail : ∀ t a, c.inv (count i) a t → Terminal im t (rest a) k p q) (h : Hash) :
    VerifyStages.Across im h s (candidate.digits i + p) (layerBound i 21 + (∑ j, c.fee j) + q) :=
  (finish (post := c.inv (count i)) (c.sim hr entry) tail).across h

/-- The four layers' step and ordinary-cycle allowances before caller
fees. Even zero digits pay the fixed part of their routine's bound. -/
theorem allowances :
    (∑ i, layerBound i 19) = 33814 ∧ (∑ i, layerBound i 21) = 37138 := by
  have eq (i : Fin 4) (rate : Nat) : layerBound i rate = Charges.layerCost ⟨26,rate,0⟩ i := by
    simp only [layerBound, Charges.layerCost, Charges.total, Nat.add_zero, Nat.mul_comm]
  simp only [eq, (four_layers _).2]
  decide

#print axioms Terminal.halt
#print axioms finish
#print axioms Terminal.across
#print axioms Calls.sim
#print axioms Calls.across
#print axioms allowances
end Alias29.U2752.VerifyChains.Whole
