import SignLogCapExit2752

/-! The failure frame of the owner terminal (F, A, moveF and backZero of
SignLogInstalledGridOwnerTrace2752 on bramcohen/w2-installed-grid). It holds the stack
base, the two counters at their incremented values, the saved owner position, the
history and the scan carry. It is kept across a run by equality on the frame words. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog.Refusal (Row)
open SignerLog.Scan (Both SavedFor failedStage)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
set_option autoImplicit false

variable {entry tree s v w : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place}

/-- F of the trace spec. -/
def OwnerFrame (entry tree : MachineState) (h : Hash) (mark : Mark) (fs : History Place)
    (i j : ℕ) (p : Place) (v : MachineState) : Prop :=
  v.getReg .x2 = 0x18d0 ∧ v.getMem 0x18d0 = BitVec.ofNat 64 (i+1) ∧
    (v.getMem 0x18d8).toNat = j+1 ∧ (v.getMem 4320).toNat = SignerLog.Keys.pos p ∧
    Both fs v ∧ Carry entry tree h mark v

/-- A of the trace spec: the words the frame reads. -/
def FrameWord (q : Word) : Prop :=
  StableWord q ∨ SignerLog.Refusal.Region q ∨ q = 0x18d0 ∨ q = 0x18d8 ∨ q = 4320

/-- moveF. -/
theorem OwnerFrame.move (f : OwnerFrame entry tree h mark fs i j p v)
    (keep : ∀ q, FrameWord q → w.getMem q = v.getMem q) (sp : w.getReg .x2 = 0x18d0) :
    OwnerFrame entry tree h mark fs i j p w := by
  obtain ⟨_,ix,paid,pos,both,carry⟩ := f
  refine ⟨sp,(keep _ (.inr (.inr (.inl rfl)))).trans ix,?_,?_,
    both.frame fun q hq => keep q (.inr (.inl hq)),carry.transfer fun q hq => keep q (.inl hq)⟩
  · rw [keep _ (.inr (.inr (.inr (.inl rfl))))]
    exact paid
  · rw [keep _ (.inr (.inr (.inr (.inr rfl))))]
    exact pos

/-- backZero: at an owner caller the frame and the original scan give `Back`. -/
theorem OwnerFrame.back {r : Row} (scan : ScanAt entry tree h mark fs i j s)
    (f : OwnerFrame entry tree h mark fs i j p v) (owner : failedStage r = .owner)
    (pc : v.pc = r.caller) : Back entry tree h mark fs i j p r v := by
  obtain ⟨sp,ix,paid,pos,both,carry⟩ := f
  refine ⟨pc,sp,scan.live,scan.order,ix,paid,scan.length,both,carry,?_⟩
  rw [owner]
  exact pos

#print axioms OwnerFrame.move
#print axioms OwnerFrame.back
end Alias29.U2752.LogCap
