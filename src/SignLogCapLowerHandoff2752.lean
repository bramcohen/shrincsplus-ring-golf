import SignLogCapLowerReturned2752
import SignLogCapLowerVisit2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads (appending scanning scanPC appendPC pairPC advancePC tagPC missPC scan_call append_call)
open LogHeads.Append (parent pointer bucket Outcome)
open LogHeads.Scan (Suffix Held saved cur)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
open LowerFrames (seekPC addr)
open OwnerMatched.Meter (pending pending_label pending_bucket)
open LowerFrames (count)
open WordMem
open OwnerMatched.Meter (Effect)
open TopHash (start slot)
open Signer.Scan.Attached.Route.LowerCall (Safe Transfer Stop Again)
open Uniform2752.Digest (Place)
open LowerFrames (count_le addr_nat base)
variable {l : Layer} {s t u : MachineState} {j n : Nat} {d : Word} {xs : List Word}

theorem off_transfer (ptr : s.getReg .x4 = addr j) (high : j < 1984)
    (reg : t.getReg .x2 = s.getReg .x2)
    (mem : ∀ x, Untouched x → x ≠ s.getReg .x4 → t.getMem x = s.getMem x) :
    Transfer s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 := by
  have bound : 0x92000 ≤ (s.getReg .x4).toNat ∧ (s.getReg .x4).toNat < 0xb2000 := by
    rw [ptr,addr_nat high.le,base]
    omega
  have keep (x : Word) (hx : Safe x ∨ x = 0xb2000 ∨ x = 0xb2010 ∨ x = 0x18f8) :
      t.getMem x = s.getMem x := by
    have range : x.toNat < 0x2000 ∨ (0x10000 ≤ x.toNat ∧ x.toNat < 0x80000) ∨
        (0xb2000 ≤ x.toNat ∧ x.toNat < 0xc0000) ∨ 0xff6000 ≤ x.toNat := by
      rcases hx with ok | rfl | rfl | rfl
      · unfold Safe at ok; omega
      all_goals decide
    exact mem _ (by unfold Untouched OffArena; omega) (by intro eq; rw [eq] at range; omega)
  exact ⟨⟨reg,keep _ (.inr (.inl rfl)),keep _ (.inr (.inr (.inl rfl))),
    fun x hx => keep x (.inl hx)⟩,keep _ (.inr (.inr (.inr rfl)))⟩

theorem Returned.transfer (e : Returned l s t) (ptr : s.getReg .x4 = addr j)
    (hi : j < count l) : Transfer s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 :=
  off_transfer ptr (hi.trans_le (count_le l)) (e.regs _ (by decide)) e.mem

theorem miss_index (p : Place) (ctrl : s.getReg .x3 = 0xb2000)
    (ptr : s.getReg .x4 = addr j) (hi : j < count l)
    (space : TopHash.Space s) (fin : slot s = record l j n) (lt : n < capacity l j)
    (f : TopHash.Frame s t)
    (out : Outcome (LogHeads.Append.loaded (appending l (pending l t))) u d xs 256)
    (pc : u.pc = missPC l) (mem : u.mem = (pending l t).mem) :
    Transfer s u ∧ u.getMem 0x18f8 = s.getMem 0x18f8 ∧ Stop p l u ∧ ∀ h v, ¬Again h l u v := by
  have reg : u.getReg .x2 = t.getReg .x2 := out.regs .x2 (by decide)
  have control : u.getReg .x3 = t.getReg .x3 := out.regs .x3 (by decide)
  obtain ⟨room,dst,_⟩ := space.move f
  have keep := untouched_pending (l := l) room hi (dst.trans fin) lt
  have same (x : Word) (hx : Untouched x) (_ : x ≠ s.getReg .x4) : u.getMem x = s.getMem x := by
    refine (congrFun mem x).trans ((keep x hx.1).trans ?_)
    rcases hx.2 with low|high|rfl
    · exact f.mem _ (.inl low)
    · exact f.mem _ (.inr high)
    · exact f.tree
  obtain ⟨tr,pad⟩ := off_transfer ptr (hi.trans_le (count_le l))
    (reg.trans (f.regs .x2 (by decide))) same
  exact ⟨tr,pad,miss_stop p (control.trans ((f.regs .x3 (by decide)).trans ctrl)) pc⟩

#print axioms Returned.transfer
#print axioms miss_index
end Alias29.U2752.LogHeap.Meter
