import Uniform2752JoinLinked

/-! Read a child whose lazy prefix may be shorter than its parent's
requested count. The label and the HASH value use the same slot. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open JoinRecover (Child)
open TopBatch (w)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (read_word)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 13000

structure Served (s : MachineState) (c : Child) (m n : Nat) : Prop where
  low : 0x2060 ≤ c.start
  high : c.start+32*c.first.length ≤ 2^24
  aligned : c.start%8 = 0
  stored : JoinBand.Stored s c.start m c.value (c.first.take n)

variable {c l r : Child} {s : MachineState} {m n a : Nat}

theorem Served.delivered (h : Served s c m n) : Delivered s c n := by
  refine ⟨h.low,h.high,h.aligned,?_⟩
  intro i hi seen
  have lt : i < (c.first.take n).length := by rw [List.length_take];omega
  have cell := (h.stored i lt).value
  rw [List.getElem_take] at cell
  exact cell

theorem Served.labels (h : Served s c m n) : Labels s m c n := by
  intro i seen hi p addr
  have := h.aligned
  have := h.high
  have lt : i < (c.first.take n).length := by rw [List.length_take];omega
  have cell := (h.stored.fields h.aligned (by rw [List.length_take];omega) i lt).1
  rw [List.getElem_take] at cell
  rw [TopSeek.label,← read_word s p (by omega) 24,addr]
  exact cell

theorem Served.full (lo : 0x2060 ≤ c.start)
    (hi : c.start+32*c.first.length ≤ 2^24) (align : c.start%8 = 0)
    (data : JoinBand.Stored s c.start m c.value c.first) : Served s c m n := by
  refine ⟨lo,hi,align,?_⟩
  intro i lt
  have le : i < c.first.length := by rw [List.length_take] at lt;omega
  rw [List.getElem_take]
  exact data i le

theorem served_row (left : Served s l m ((a+2)/2)) (right : Served s r m ((a+1)/2))
    (fields : JoinRange.Fields s l.first.length r.first.length a)
    (drawn : (TopSeek.startAt s .x9).toNat = if a%2 = 0 then l.start else r.start)
    (other : (TopSeek.startAt s .x8).toNat = if a%2 = 0 then r.start else l.start) :
    Row s l r m a := ⟨fields,drawn,other,left.labels,right.labels⟩

#print axioms Served.delivered
#print axioms served_row
end Alias29.U2752.JoinPick
