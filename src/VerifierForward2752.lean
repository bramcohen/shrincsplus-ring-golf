import VerifierForwardRows
import VerifierPathDivide2752

/-! From successful unpack to the guard chain at PC 6928. The first
mark comes from the unpacked guard, and x19 starts at sibling 46. -/
namespace Alias29.U2752.Verifier.Forward
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1700000

variable {s t u : MachineState}

/-- A row occupies one word. The header and zero padding are the only
other writes before starting the guard. -/
theorem Frame.away {i : Nat} (f : Frame s t i) (hi : i ≤ 46) (a : Word)
    (n : a ≠ 4096) (p : a ≠ 4112) (out : a.toNat < 5184 ∨ 5552 ≤ a.toNat) :
    t.getMem a = s.getMem a := by
  apply f a n p
  intro j hj eq
  rw [eq,slot_nat (by omega)] at out
  omega

def serial (s : MachineState) : Word :=
  let col := (extractHalfword (item s 45) 0).zeroExtend 64
  (45#64 <<< (26 : Nat)) + (col <<< (14 : Nat)) + 256

def guardDigit (s : MachineState) := (s.getByte 5166).zeroExtend 64

structure Guard (s t : MachineState) : Prop where
  entry : t.pc = 6928
  state : t.getReg .x2 = s.getReg .x2
  radix : t.getReg .x3 = 131
  mode : t.getReg .x5 = 0
  pointer : t.getReg .x8 = slot 45
  row : t.getReg .x9 = 45
  input : t.getReg .x10 = 4096
  len : t.getReg .x11 = 64
  result : t.getReg .x12 = 4160
  lo : t.getReg .x13 = s.getMem 8192
  mid : t.getReg .x14 = s.getMem 8200
  high : t.getReg .x15 = s.getMem 8208
  sibling : t.getReg .x19 = 9664
  base : t.getReg .x29 = serial s
  limit : t.getReg .x24 = serial s + 8704
  current : t.getReg .x28 = serial s + ((guardDigit s + 13) <<< (8 : Nat))
  nonce : t.getReg .x30 = s.getMem 0x3120 <<< (32 : Nat)
  head : t.getMem 4096 = header s
  pad : t.getMem 4112 = 0
  saved : ∀ i, i < 46 → t.getMem (slot i) = item s i
  frame : Frame s t 46

private theorem finish (r : Row s t 46) :
    ∃ u, Steps image t 21 21 u ∧ Guard s u := by
  have ok : rewind.res.obligs t := by
    simp only [Result.obligs, rewind.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      r.cur.addr, r.cur.port]
    decide
  have steps := run 44 21 rewind (by decide) t (r.atLoop.trans (if_neg (by decide))) ok
  have ptr : t.getReg .x8 + 18446744073709551608#64 = slot 45 := by
    rw [r.cur.addr]; rfl
  have last : t.getReg .x9 + 18446744073709551615#64 = 45 := by
    rw [r.cur.index]; rfl
  have data : t.getMem (slot 45) = item s 45 := r.saved 45 (by decide)
  have anchor : (rewind.res.toState t).getReg .x29 = serial s := by
    change ((t.getReg .x9 + 18446744073709551615#64) <<< (26 : Nat)) +
      ((extractHalfword (t.getMem (t.getReg .x8 + 18446744073709551608#64)) 0).zeroExtend 64
        <<< (14 : Nat)) + 256 = _
    rw [ptr, last, data]
    rfl
  have byte : (rewind.res.toState t).getReg .x6 = (guardDigit s + 13) <<< (8 : Nat) := by
    change ((extractByte (t.getMem (t.getReg .x10 + 1064)) 6).zeroExtend 64 + 13)
      <<< (8 : Nat) = _
    rw [r.cur.port, r.frame.away le_rfl _ (by decide) (by decide) (by decide)]
    rfl
  refine ⟨_,steps,rfl,r.state,rfl,r.hash,ptr,last,r.cur.port,r.len,r.result,
    r.frame.away le_rfl 8192 (by decide) (by decide) (by decide),
    r.frame.away le_rfl 8200 (by decide) (by decide) (by decide),
    r.frame.away le_rfl 8208 (by decide) (by decide) (by decide),
    rfl,anchor,?_,?_,r.nonce,r.head,r.pad,r.saved,r.frame⟩
  · rw [← anchor]
    change _ + 8960#64 = _ + 256#64 + 8704#64
    rw [BitVec.add_assoc]
    rfl
  · rw [← anchor, ← byte]
    rfl

/-- No assumptions on the registers, decoded fields or table contents. -/
theorem to_guard (hp : s.pc = 6496) :
    ∃ t k, Steps image s k k t ∧ 918 ≤ k ∧ k ≤ 1010 ∧ Guard s t := by
  obtain ⟨u,k,h,lo,hi,row⟩ := walk hp 46 le_rfl
  obtain ⟨t,run,post⟩ := finish row
  exact ⟨t,_,h.trans run,by omega,by omega,post⟩

/-- The actual successful last division and the guard entry have the
same last path record and modulus. -/
theorem from_last {k : Fin 4} {m x : Nat} (e : PathDivide.Entry s k m x)
    (small : x < 33536) :
    ∃ u t j, PathDivide.Stored s u x ∧ Guard u t ∧ 918 ≤ j ∧ j ≤ 1010 ∧
      Steps image s (FirstDivide.instructions m 0 + 29 + j)
        (FirstDivide.cycles m 0 + 29 + j) t ∧
      ∀ p : Word, 8192 ≤ p.toNat → t.getMem p = u.getMem p := by
  obtain ⟨u,front,pc,stored⟩ := e.advance small
  obtain ⟨t,j,run,lo,hi,post⟩ := to_guard pc
  refine ⟨u,t,j,stored,post,lo,hi,front.trans run,?_⟩
  intro p large
  apply post.frame.away le_rfl p _ _ (.inr (by omega)) <;>
    rintro rfl <;> exact absurd large (by decide)

end Alias29.U2752.Verifier.Forward
