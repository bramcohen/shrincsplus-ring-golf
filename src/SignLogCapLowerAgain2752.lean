import SignLogCapLowerAdvance2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route (depth)
open Signer.Scan.Attached.Route.LowerCall (Again)
open Signer.Scan.Stores.UpperOffer (Snapshot Outside)
open Signer.Scan.Stores.UpperOffer.Callback (Away Unchanged)
open Uniform2752.Digest (Place)
open LowerFrames (seekPC)
open LogHeads.FreshDraw (RootState drawChild)
open TopSeek (first)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {h : Hash} {p : Place} {s t u : MachineState} {step : ℕ}
    {x : Word} {q : Word × Word} {n : ℕ}

theorem ExceptRoot.linked (e : ExceptRoot s t) (a : Linked p l s n q) :
    Linked p l t n q := by
  apply a.frame
  intro z hz hi
  unfold Signer.Scan.Lower.Cell at hz
  apply e
  intro eq
  have num := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add,show (16 : Word).toNat = 16 by rfl,Nat.mod_eq_of_lt (by omega),
    show (0x92058 : Word).toNat = 0x92058 by rfl] at num
  omega

theorem supplier_again (e : ExceptRoot s t) (go : Again h l t u) (step : ℕ) :
    first u (drawChild 0x92040 step) = first s (drawChild 0x92040 step) := by
  have atChild (w : Word) (a : w = 0x92080 ∨ w = 0x920c0) :
      u.getMem w = s.getMem w := by
    refine (go.done.frame _ ?_ ?_).trans (e _ ?_) <;> rcases a with rfl|rfl <;>
      (try simp only [Away,Outside,Unchanged]) <;> decide
  unfold first
  have child : drawChild 0x92040 step = 0x92080 ∨ drawChild 0x92040 step = 0x920c0 := by
    rcases show step%2 = 0 ∨ step%2 = 1 by omega with z|z <;>
      rw [drawChild,z] <;> decide
  rw [atChild _ child]

theorem resume_root (a : RootState s 0x92040 step)
    (root : s.getReg .x4 = 0x92040) (go : Again h l s t) :
    t.pc = seekPC l ∧ t.getReg .x4 = 0x92040 ∧ RootState t 0x92040 step := by
  obtain ⟨pc,mode⟩ := after_seek go a.lazyMode
  have eq (w : Word) (v : w = 0x92050 ∨ w = 0x92058) : t.getMem w = s.getMem w := by
    apply go.done.frame <;> rcases v with rfl|rfl <;> (try simp only [Away,Outside,Unchanged]) <;> decide
  refine ⟨pc.trans (by cases l <;> rfl),(congrArg Snapshot.node go.done.snapshot).trans root,
    a.layout,a.stepLt,(congrArg Snapshot.root go.done.snapshot).trans a.rootReg,mode,?_,?_⟩
  · change (extractWord32 (t.getMem 0x92050) 0).zeroExtend 64 = _
    rw [eq _ (.inl rfl)]
    exact a.leftPtr
  · change ((extractWord32 (t.getMem 0x92058) 0).zeroExtend 64).toNat = _
    rw [eq _ (.inr rfl)]
    exact a.stepVal

#print axioms ExceptRoot.linked
#print axioms supplier_again
#print axioms resume_root
end Alias29.U2752.LogHeap.Meter
