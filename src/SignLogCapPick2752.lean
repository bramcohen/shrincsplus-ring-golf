import SignLogCapBankBase2752

/-! See docs/reduction/SignLogCapPick2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open TopSeek (field draw other side offset Span)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def childFrame (z : Site) (b : Bool) := z.rootAddr + (if b then 64 else 128)
def ordinal (b : Bool) (j : Nat) := 2*j + (if b then 0 else 1)
def itemPtr (z : Site) (s : MachineState) (b : Bool) (j : Nat) :=
  TopSeek.first s (z.childFrame b) + BitVec.ofNat 64 (32*j)

structure Pick (z : Site) (s : MachineState) (b : Bool) (j : Nat) : Prop where
  root : s.getReg .x4 = z.rootAddr
  ref : s.getReg .x4 = s.getReg .x6
  mode : s.getReg .x7 = 0
  left : TopSeek.field s 16 = z.rootAddr + 64
  step : (TopSeek.field s 24).toNat = ordinal b j
  clear : TopSeek.field s 28 = 0

variable {z : Site} {s : MachineState} {b : Bool} {j : Nat}

theorem child_span (z : Site) (b : Bool) : Span (z.childFrame b) 64 := by
  cases z <;> cases b <;> simp only [Span,childFrame,rootAddr] <;> decide

theorem child_other (z : Site) (b : Bool) : z.childFrame b ^^^ 64 = z.childFrame (!b) := by
  cases z <;> cases b <;> simp only [childFrame,rootAddr] <;> decide

theorem Pick.bit (a : Pick z s b j) : side (TopSeek.field s 24) = if b then 0 else 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [side,BitVec.toNat_and,a.step,show (1 : Word).toNat = 1 from rfl,Nat.and_one_is_mod]
  cases b <;> simp only [ordinal,Bool.false_eq_true,if_false,if_true,
    show (1 : Word).toNat = 1 from rfl,show (0 : Word).toNat = 0 from rfl] <;> omega

theorem Pick.frames (a : Pick z s b j) :
    draw s = z.childFrame b ∧ other s = z.childFrame (!b) := by
  rw [draw,other,a.left,offset,a.bit]
  cases z <;> cases b <;> exact ⟨rfl,rfl⟩

theorem Pick.current (a : Pick z s b j) (small : j < 12250) :
    source s = z.itemPtr s b j := by
  rw [source,itemPtr,a.frames.1]
  have half : (TopSeek.field s 24).toNat / 2 = j := by
    rw [a.step]
    cases b <;> simp only [ordinal,Bool.false_eq_true,if_false,if_true] <;> omega
  apply congrArg (TopSeek.first s (z.childFrame b) + ·)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  omega

theorem Pick.empty (a : Pick z s b j) : Scan.saved s = 0 := by
  have span : Span (s.getReg .x4) 64 := by
    rw [a.root]
    cases z <;> simp only [Span,rootAddr] <;> decide
  have eq : TopSeek.field s 28 = Scan.saved s := by
    unfold TopSeek.field Scan.saved Scan.cur Append.pointer
    rw [TopSeek.word_eq_getWord32 span.1]
    rfl
  exact eq.symm.trans a.clear

end Alias29.U2752.LogHeads.Bucket.Site
