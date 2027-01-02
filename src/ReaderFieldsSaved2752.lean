import ReaderFieldsAgreement2752
import SignHeadReveals
import SignLogOwnerCopied2752

/-! All saved slots on the paid path, including field 133. See R9aFields2752. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer lower markValue)
open Attached.Route (HeadTrail HeadFrame FixedHead)
open Attached.Route.HeadTrail (fieldOf triple_mark)
open PathWire (Span Prior)
open Signer.PackValue (triple)
open OwnerFinish.Reads (savedSlot)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {x : Paid} {d w u z a b s t : MachineState} {y : ℕ}

def revealed (pr : Prior x.p d z) (l : Layer) (j : ℕ) :=
  OwnerCodec.bytes (markValue l (pr.first (lower l)) j)

def savedValue (pr : Prior x.p d z) (iso : MachineState) (i : ℕ) :=
  if i < 48 then triple iso.mem i
  else if i < 91 then revealed (x := x) pr .ht0 (i-69)
  else if i < 112 then revealed (x := x) pr .ht1 (i-91)
  else revealed (x := x) pr .ht2 (i-112)

theorem Front.lowSaved (f : Front x d w y u z a b) (k : Held a b s t) :
    FixedHead s b :=
  f.pair.fixed.move k.left (fun _ _ => rfl)

theorem Front.upperSaved (f : Front x d w y u z a b) (k : Held a b s t)
    {pr : Prior x.p d z} (trail : HeadTrail pr) (l : Layer) {j : ℕ}
    (hj : j < Attached.count l) :
    triple s.mem (fieldOf l + j) = revealed (x := x) pr l j := by
  have za : Span z a := fun q lo hi => f.pair.first.storage q (.inl (.inr ⟨lo,hi⟩))
  have frame : HeadFrame z a := fun q hq => f.pair.first.storage q (.inr hq)
  have last : Span a s := fun q lo hi => k.left q (by omega)
  exact triple_mark ((trail.move za frame).move last k.left.head) l hj

theorem Front.savedSlots (f : Front x d w y u z a b) (k : Held a b s t) :
    ∃ pr : Prior x.p d z, pr.call2 = w ∧ pr.ring = z ∧ HeadTrail pr ∧
      ∀ i, savedSlot i → triple s.mem i = savedValue (x := x) pr b i := by
  obtain ⟨pr,call,ring,trail,_⟩ := f.trail
  refine ⟨pr,call,ring,trail,?_⟩
  intro i hi
  unfold savedSlot at hi
  unfold savedValue
  split
  · exact (f.lowSaved k i (by omega) (by omega) (by omega)).symm
  split
  · have eq := f.upperSaved k trail .ht0 (j := i-69) (by simp only [Attached.count]; omega)
    rw [show fieldOf .ht0 + (i-69) = i by simp only [fieldOf]; omega] at eq
    exact eq
  split
  · have eq := f.upperSaved k trail .ht1 (j := i-91) (by simp only [Attached.count]; omega)
    rw [show fieldOf .ht1 + (i-91) = i by simp only [fieldOf]; omega] at eq
    exact eq
  · have eq := f.upperSaved k trail .ht2 (j := i-112) (by simp only [Attached.count]; omega)
    rw [show fieldOf .ht2 + (i-112) = i by simp only [fieldOf]; omega] at eq
    exact eq

#print axioms Front.lowSaved
#print axioms Front.upperSaved
#print axioms Front.savedSlots
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
