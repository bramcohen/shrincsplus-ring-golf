import SignPathAdvance

/-! The success path from a lower tree's result test until control
enters the next tree or the ring routine. No HASH occurs here. -/
namespace Alias29.U2752.Signer.Scan.Attached
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1400000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {l : Layer} {r k i : Nat} {p : Lower.Pairs} {s t u : MachineState}

def unchanged (l : Layer) (k : Nat) (x : Word) : Prop :=
  Lower.Protected (lower l) k x ∧ x ≠ 0x18f8 ∧
    (x.toNat < markBase l ∨ markBase l + 24*count l ≤ x.toNat)

structure Handoff (l : Layer) (r k : Nat) (p : Lower.Pairs) (s t : MachineState) : Prop where
  base : t.getReg .x2 = 0x18d0
  next : Next l s t
  strip : Lower.Strip (lower l) r 0 k (Lower.depth (lower l) r) p s t
  lo : t.getMem (Lower.carrySlot (lower l)) =
    HT3.low (Lower.label (lower l) r p s / Lower.divisor (lower l))
  hi : t.getMem (Lower.carrySlot (lower l)+8) =
    HT3.high (Lower.label (lower l) r p s / Lower.divisor (lower l))
  target : t.getMem 0x18f0 = HT3.word (Lower.label (lower l) r p s % Lower.divisor (lower l))
  nonce : t.getMem (Lower.nonceSlot (lower l)) = Lower.nonce s (Lower.chosen (lower l) r 0 p)
  cursor : t.getMem 0x1908 = HT3.dst (k + Lower.depth (lower l) r)
  marks : revealed l s t
  frame : ∀ x, unchanged l k x → t.getMem x = s.getMem x
  keep : ∀ x, RetryWord x ∨ Bitmap.Region x → t.getMem x = s.getMem x

theorem Handoff.counters (out : Handoff l r k p s t) (x : Word)
    (hx : x ∈ [0x18d0,0x18d8,0x1910,0x1918,0x1920]) : t.getMem x = s.getMem x := by
  apply out.frame
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> cases l <;>
    exact ⟨⟨.inl (by decide),by decide⟩,by decide,.inl (by decide)⟩

theorem assemble {v : MachineState} (a : Inputs l r k p s)
    (path : Lower.Output (lower l) r k p s u)
    (frame : Reveal.Frame u v (markBase l) (markBase l+24*count l)) (marks : revealed l s v)
    (jump : Next l v t) (base : t.getReg .x2 = 0x18d0)
    (pad : ∀ x, x ≠ 0x18f8 → t.getMem x = v.getMem x) : Handoff l r k p s t := by
  have bounds := mark_bounds l
  have room := a.room
  have outside (x : Word) (hx : 0x70c90 ≤ x.toNat) : t.getMem x = u.getMem x := by
    refine (pad _ ?_).trans (frame x (.inr (by omega)))
    intro e; rw [e] at hx; exact absurd hx (by decide)
  have same : v.getMem 4320 = s.getMem 4320 :=
    (frame 4320 (.inl (by cases l <;> decide))).trans
      (path.frame 4320 ⟨.inl (by decide),by cases l <;> decide⟩)
  refine ⟨base,jump.shift same,?_,(outside (Lower.carrySlot (lower l)) (by cases l <;> decide)).trans path.lo,
    (outside (Lower.carrySlot (lower l)+8) (by cases l <;> decide)).trans path.hi,?_,
    (outside (Lower.nonceSlot (lower l)) (by cases l <;> decide)).trans path.leafNonce,?_,marks.keep pad,?_,?_⟩
  · intro q hq
    have size := Lower.dst_nat (k := k+q+1) (by omega)
    have high : 0x70c90 ≤ (HT3.dst (k+q+1)+8).toNat := by
      rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [outside (HT3.dst (k+q+1)) (by omega),outside _ high]
    exact path.strip q hq
  · exact (pad 0x18f0 (by decide)).trans
      ((frame 0x18f0 (.inl (by cases l <;> decide))).trans path.target)
  · exact (pad 0x1908 (by decide)).trans
      ((frame 0x1908 (.inl (by cases l <;> decide))).trans path.path)
  · rintro x ⟨lowerFrame,notPad,outsideMarks⟩
    exact (pad x notPad).trans ((frame x outsideMarks).trans (path.frame x lowerFrame))
  · intro x hx
    have notPad : x ≠ 0x18f8 := by
      rintro rfl
      exact absurd hx (by unfold RetryWord Bitmap.Region; decide)
    have saved := frame.saved (by omega) (by omega)
    exact (pad x notPad).trans ((saved.1 x hx).trans (path.keep (by omega) x hx))

def stepBound (l : Layer) (r : Nat) :=
  684*Lower.depth (lower l) r + 682 + revealSteps l + advanceCost l
def cycleBound (l : Layer) (r : Nat) :=
  699*Lower.depth (lower l) r + 688 + revealCycles l + advanceCost l

/-- The bound starts at the result PC. For HT2 and HT1 it includes
the call instruction and ends before the next tree's first instruction. -/
theorem Inputs.handoff (a : Inputs l r k p s) (pc : s.pc = resultPC l)
    (hit : s.getReg .x10 = 1) :
    ∃ t n c, Steps image s n c t ∧ n ≤ stepBound l r ∧ c ≤ cycleBound l r ∧ Handoff l r k p s t := by
  obtain ⟨u,n,c,go,cap,cc,path⟩ := a.after_dispatch pc hit
  obtain ⟨v,copy,here,x2,frame,marks⟩ := a.reveal path
  obtain ⟨t,call,jump,base,pad⟩ := advance here x2
  unfold stepBound cycleBound
  exact ⟨_,_,_,(go.trans copy).trans call,by omega,by omega,assemble a path frame marks jump base pad⟩

end Alias29.U2752.Signer.Scan.Attached
