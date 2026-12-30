import ReaderFieldsDigits2752

/-! See ReaderInstalledProducer2752 §37. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer markValue)
open Attached.Route.LowerCall (parent)
open Stores.UpperOffer.Callback (Completed Back decoded)
open Uniform2752.CountScreen (layer)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

structure UpperMarks where
  answer : Layer → BitVec 256
  bank : Layer → ℕ → ℕ → Reveal.Record

def selectedDigit (l : Layer) (a : BitVec 256) (j : ℕ) :=
  if h : j < Attached.count l then
    decoded (parent l) a ⟨j,by
      have len : (layer (parent l).idx).plain + 9 = Attached.count l := by cases l <;> decide
      omega⟩
  else 0

def UpperMarks.cut (m : UpperMarks) (l : Layer) (j : ℕ) :=
  Attached.width l j - 1 - selectedDigit l (m.answer l) j

def UpperMarks.field (m : UpperMarks) (l : Layer) (j : ℕ) :=
  (OwnerCodec.bytes (m.bank l j (m.cut l j))).toNat

def placed (l : Layer) (t : MachineState) (j k : ℕ) : Reveal.Record :=
  match l with
  | .ht0 => Reveal.lowerValue t (Reveal.atN (Reveal.Lower.bank .one + 24*(43*j+k)))
  | .ht1 => Reveal.lowerValue t (Reveal.atN (Reveal.Lower.bank .two + 24*(54*j+k)))
  | .ht2 =>
    let n := Reveal.Top.offset (t.getMem 0x1100).toNat j + k
    ⟨t.getMem (Reveal.Top.low n), t.getMem (Reveal.Top.low n+8),
      (t.getWord32 (Reveal.Top.high n)).zeroExtend 64⟩

structure AlignedUpper (m : UpperMarks) (l : Layer) (t : MachineState) : Prop where
  selected : ∃ s, Completed (parent l) s t (m.answer l) ∧ Back (parent l) t 1
  cells : ∀ j, j < Attached.count l →
    m.bank l j (m.cut l j) = placed l t j (m.cut l j)

variable {m : UpperMarks} {l : Layer} {t : MachineState}

theorem AlignedUpper.digit (ok : AlignedUpper m l t) (j : ℕ) (hj : j < Attached.count l) :
    (Reveal.digit t j).toNat = selectedDigit l (m.answer l) j := by
  obtain ⟨s,done,back⟩ := ok.selected
  have len : (layer (parent l).idx).plain + 9 = Attached.count l := by cases l <;> decide
  let i : Fin ((layer (parent l).idx).plain + 9) := ⟨j,by omega⟩
  have word := done.output (done.selected_iff.mp back).1 i
  rw [selectedDigit,dif_pos hj,Reveal.digit,Reveal.atN,Nat.mul_comm 8]
  exact word

theorem AlignedUpper.read (ok : AlignedUpper m l t) (j : ℕ)
    (hj : j < Attached.count l) :
    m.field l j = (OwnerCodec.bytes (markValue l t j)).toNat := by
  rw [UpperMarks.field,ok.cells j hj,UpperMarks.cut,← ok.digit j hj]
  cases l <;> rfl

#print axioms AlignedUpper.digit
#print axioms AlignedUpper.read
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
