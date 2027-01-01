import ReaderMeasurePrefix2752
import SignLogImage2752
import SignOwnerPathCode

/-! First return on the sign image with explicit retry predicates.
See ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.SignerLog (sub)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix)
open Alias29.U2752.Signer.Scan.OwnerPath (Height resume)
open Alias29.U2752.KeygenPath (selfRunUntil)
open Uniform2752.Reader.Program (queryList)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

def cut (s : MachineState) := s.pc = 0x8ce8 ∨ s.pc = 0x136c

def Hit (h : Hash) (s : MachineState) (i : ℕ) :=
  ∃ (t : MachineState) (l : Height), Prefix (sub.image .sign) h cut s t i ∧
    t.pc = resume l ∧ t.getReg .x10 = 1

variable (R : MachineState → ℕ → Prop)

def At (h : Hash) (s : MachineState) (i : ℕ) :=
  Hit h s i ∧ ∀ j, j < i → ¬ Hit h s j ∧
    ∀ t k, Prefix (sub.image .sign) h cut s t j → ¬ R t k

def first (h : Hash) (s : MachineState) := ∃ i, At R h s i

def reads (h : Hash) (s : MachineState) (i : ℕ) :=
  queryList h (selfRunUntil (sub.image .sign) cut i s)

variable {h g : Hash} {s : MachineState} {i : ℕ}

theorem hit_iff (same : ∀ q ∈ reads h s i, h q = g q) : Hit h s i ↔ Hit g s i := by
  unfold Hit
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr_left fun _ => prefix_iff same

theorem at_iff (same : ∀ j ≤ i, ∀ q ∈ reads h s j, h q = g q) :
    At R h s i ↔ At R g s i := by
  unfold At
  refine and_congr (hit_iff (same i le_rfl)) (forall_congr' fun j => ?_)
  exact forall_congr' fun hj => and_congr (not_congr (hit_iff (same j hj.le)))
    (forall_congr' fun _ => forall_congr' fun _ =>
      imp_congr (prefix_iff (same j hj.le)) Iff.rfl)

def Recorded (h g : Hash) (s : MachineState) : Prop :=
  (∃ i, At R h s i ∧ ∀ j ≤ i, ∀ q ∈ reads h s j, h q = g q) ∨
    (∀ j, ∀ q ∈ reads h s j, h q = g q)

theorem first_iff (keep : Recorded R h g s) : first R h s ↔ first R g s := by
  rcases keep with ⟨i,hi,agree⟩ | agree
  · exact iff_of_true ⟨i,hi⟩ ⟨i,(at_iff R agree).mp hi⟩
  exact exists_congr fun _ => at_iff R (fun j _ => agree j)

#print axioms hit_iff
#print axioms at_iff
#print axioms first_iff
end
end Uniform2752.Reader.Prep.Measure.Owner
