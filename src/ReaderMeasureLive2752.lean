import ReaderMeasureOwner2752

/-! Retain the original trace only until a hit or a retry.
See ReaderMeasureSpace2752, One-sided support test. -/
namespace Uniform2752.Reader.Prep.Measure.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.SignerLog (sub)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable (R : MachineState → ℕ → Prop) {h g : Hash} {s : MachineState} {i : ℕ}

def Live (h : Hash) (s : MachineState) (i : ℕ) :=
  ∀ j, j < i → ¬ Hit h s j ∧
    ∀ t k, Prefix (sub.image .sign) h cut s t j → ¬ R t k

def Retained (h g : Hash) (s : MachineState) :=
  ∀ i, Live R h s i → ∀ q ∈ reads h s i, h q = g q

theorem live_back (keep : Retained R h g s) (live : Live R g s i) : Live R h s i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j hj
    have prior : Live R g s j := fun k hk => live k (lt_trans hk hj)
    have same := keep j (ih j hj prior)
    exact ⟨fun hit => (live j hj).1 ((hit_iff same).mp hit),
      fun t k e => (live j hj).2 t k ((prefix_iff same).mp e)⟩

theorem first_retained (keep : Retained R h g s) : first R h s ↔ first R g s := by
  refine exists_congr fun i => ?_
  constructor
  · intro a
    exact (at_iff R (i := i) (h := h) (g := g) (s := s)
      (fun j hj => keep j (fun k hk => a.2 k (lt_of_lt_of_le hk hj)))).mp a
  · intro a
    have live := live_back R (i := i) keep a.2
    exact (at_iff R (i := i) (h := h) (g := g) (s := s)
      (fun j hj => keep j (fun k hk => live k (lt_of_lt_of_le hk hj)))).mpr a

#print axioms live_back
#print axioms first_retained
end
end Uniform2752.Reader.Prep.Measure.Owner
