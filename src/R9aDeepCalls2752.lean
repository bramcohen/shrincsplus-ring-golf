import SignLogRingTwinDescend2752
import SignLogA5RingRange2752

/-! See R9aDeep2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.RingRows.Twin.Cross
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

structure Fixed (s t : MachineState) : Prop where
  header : t.getMem 4096 = s.getMem 4096
  pad : t.getMem 4112 = s.getMem 4112
  low : t.getMem 16 = s.getMem 16
  high : t.getMem 24 = s.getMem 24
  cap : ∀ j, j ≤ 45 → degree t j = degree s j

theorem Fixed.move {s t u v : MachineState} (eq : Fixed s t) (l : Frame s u) (r : Frame t v) :
    Fixed u v := by
  constructor
  · rw [r 4096 (by decide),l 4096 (by decide),eq.header]
  · rw [r 4112 (by decide),l 4112 (by decide),eq.pad]
  · rw [r 16 (by decide),l 16 (by decide),eq.low]
  · rw [r 24 (by decide),l 24 (by decide),eq.high]
  · intro j hj
    rw [r.degree_eq hj,l.degree_eq hj,eq.cap j hj]

open LogCharge (OffPacket seed_exact pair_exact link_exact)
structure Calls (h : Hash) (s t u v : MachineState) (serial : Word) (cost : Nat) : Prop where
  left : Charge h s u 1 cost
  right : Charge h t v 1 cost
  l : Called s u serial
  r : Called t v serial
  frame : OffPacket s u
  other : OffPacket t v
  common : Fixed u v
  value : Value u v

variable {s t : MachineState}

theorem seedCall (h : Hash) (l : Port s) (r : Port t) (x : s.pc = pc 94) (y : t.pc = pc 94)
    (eq : Fixed s t) (base : t.getReg .x4 = s.getReg .x4) :
    ∃ u v, Calls h s t u v (s.getReg .x4 + w (256*35)) 24 ∧ SerialBound 45 35 u ∧ SerialBound 45 35 v := by
  obtain ⟨a,b,c⟩ := seed_exact x l h
  obtain ⟨d,e,f⟩ := seed_exact y r h
  rw [base] at e
  have same := seedQ l r eq.header eq.pad eq.low eq.high base
  have ans := reply (s := seed.res.toState s) (t := seed.res.toState t) h
    ⟨l.mode,l.input,l.len,l.output⟩ ⟨r.mode,r.input,r.len,r.output⟩ same
  exact ⟨_,_,⟨a,d,b,e,c,f,eq.move b.mem e.mem,ans.seed_value⟩,seedBound _,seedBound _⟩

theorem pairCall (h : Hash) (l : Port s) (r : Port t) (x : s.pc = pc 136) (y : t.pc = pc 136)
    (eq : Fixed s t) (serial : t.getReg .x28 = s.getReg .x28) (first : Value s t)
    (e16 : t.getReg .x16 = s.getReg .x16) (e17 : t.getReg .x17 = s.getReg .x17)
    (e18 : t.getReg .x18 = s.getReg .x18) :
    ∃ u v, Calls h s t u v (s.getReg .x28) 34 ∧
      (∀ j n, s.getReg .x3 = 131 → SerialBound j n u) ∧
      (∀ j n, t.getReg .x3 = 131 → SerialBound j n v) := by
  obtain ⟨a,b,c⟩ := pair_exact x l h
  obtain ⟨d,e,f⟩ := pair_exact y r h
  rw [serial] at e
  have same := pairQ l r eq.header eq.pad serial first.low first.mid first.high e16 e17 e18
  have ans := reply (s := pair.res.toState s) (t := pair.res.toState t) h
    ⟨l.mode,l.input,l.len,l.output⟩ ⟨r.mode,r.input,r.len,r.output⟩ same
  exact ⟨_,_,⟨a,d,b,e,c,f,eq.move b.mem e.mem,ans.pair_value first.radix⟩,
    fun j n rad => pairBound j n (s := answer h (pair.res.toState s)) rad,
    fun j n rad => pairBound j n (s := answer h (pair.res.toState t)) rad⟩

theorem linkCall (h : Hash) (l : Port s) (r : Port t) (x : s.pc = pc 168) (y : t.pc = pc 168)
    (eq : Fixed s t) (serial : t.getReg .x28 = s.getReg .x28) (first : Value s t) :
    ∃ u v, Calls h s t u v (s.getReg .x28 - 256) 27 ∧
      (∀ j n, SerialBound j (n+1) s → SerialBound j n u) ∧
      (∀ j n, SerialBound j (n+1) t → SerialBound j n v) := by
  obtain ⟨a,b,c⟩ := link_exact x l h
  obtain ⟨d,e,f⟩ := link_exact y r h
  rw [serial] at e
  have same := linkQ l r eq.header eq.pad serial first.low first.mid first.high
  have ans := reply (s := link.res.toState s) (t := link.res.toState t) h
    ⟨l.mode,l.input,l.len,l.output⟩ ⟨r.mode,r.input,r.len,r.output⟩ same
  exact ⟨_,_,⟨a,d,b,e,c,f,eq.move b.mem e.mem,ans.link_value first.radix⟩,
    fun _ _ bound => bound.link h,fun _ _ bound => bound.link h⟩


theorem Calls.kept {h : Hash} {tag : Word} {cost : ℕ} {u v : MachineState}
    (call : Calls h s t u v tag cost) : Retain s t u v :=
  fun a ha e => (call.other a ha).trans (Eq.trans e (call.frame a ha).symm)

#print axioms Fixed.move
#print axioms seedCall
#print axioms pairCall
#print axioms linkCall
#print axioms Calls.kept
end Alias29.U2752.Signer.Scan.RingRows.Twin.Cross
end
