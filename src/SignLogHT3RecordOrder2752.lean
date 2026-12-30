import SignLogHT3RecordBank2752
import SignLogHT3CursorStart2752

/-! See docs/reduction/SignLogHT3RecordOrder2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk.Bank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3
open TopBatch (read w small read_congr)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def Order (s : MachineState) (j : Nat) :=
  (s.getReg .x14 = 0 ∧ s.getReg .x8 = frame (2*j+1) ∧ s.getReg .x9 = frame (2*j)) ∨
  (s.getReg .x14 = 1 ∧ s.getReg .x8 = frame (2*j) ∧ s.getReg .x9 = frame (2*j+1))

def Positioned (s : MachineState) (j : Nat) :=
  Order s j ∧ ∃ k, (s.getReg .x16).toNat = (TopSeek.startAt s .x8).toNat + 32*k

variable {s t : MachineState} {j : Nat}

theorem order (e : TopSeek.Children s t) (kid : TopSeek.field s 16 = frame (2*j)) :
    Order t j := by
  have next : frame (2*j) + 64 = frame (2*j+1) := by
    unfold frame
    rw [show 0x92000+64*(2*j+1) = 0x92000+64*(2*j)+64 by omega]
    exact bv_ofNat_add _ 64
  have bit : TopSeek.side (TopSeek.field s 24) = 0 ∨ TopSeek.side (TopSeek.field s 24) = 1 := by
    have low : (TopSeek.field s 24 &&& (1 : Word)) =
        BitVec.setWidth 64 (BitVec.ofBool ((TopSeek.field s 24).getLsbD 0)) :=
      BitVec.and_one_eq_setWidth_ofBool_getLsbD
    rw [TopSeek.side,low]
    cases (TopSeek.field s 24).getLsbD 0 <;> decide
  unfold Order
  rw [e.bit,e.partner,e.drawn,TopSeek.draw,TopSeek.other,kid,TopSeek.offset]
  rcases bit with bit|bit
  · rw [bit]
    exact .inl ⟨rfl,next,BitVec.add_zero _⟩
  · rw [bit]
    exact .inr ⟨rfl,BitVec.add_zero _,next⟩

theorem Order.fresh (h : Order s j) (row : TopSeek.Row s t)
    (ptr : t.getReg .x16 = TopSeek.startAt s .x8) : Positioned t j := by
  constructor
  · unfold Order
    rw [row.side,row.other,row.draw]
    exact h
  · refine ⟨0,?_⟩
    rw [ptr,TopSeek.startAt,TopSeek.startAt,row.other,CursorCost.first_mem row.mem]
    rfl

theorem Order.resume (h : Order t j) (v : Grid s j)
    (base : (TopSeek.startAt t .x8).toNat =
      CursorCost.start (atFrame (2*j)) (read s (atFrame j+24)) s)
    (ptr : (t.getReg .x16).toNat = read s (atFrame j+28))
    (ne : read s (atFrame j+28) ≠ 0) : Positioned t j := by
  obtain ⟨k,eq⟩ := Or.resolve_left v ne
  exact ⟨h,k,by rw [ptr,base,eq]⟩

#print axioms order
#print axioms Order.fresh
#print axioms Order.resume
end Alias29.U2752.SignerLog.HT3Walk.Bank
