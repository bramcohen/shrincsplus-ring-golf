import SignLogRingCommon2752
import SignLogRingCalls2752
import SignLogRingPackets2752

/-! Compare concrete replies in the charged traces at all three call sites.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
open LogCharge (OffPacket seed_exact pair_exact link_exact)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

structure Both (h : Hash) (s t u v : MachineState) (serial : Word) (cost : Nat) : Prop where
  left : Charge h s u 1 cost
  right : Charge h t v 1 cost
  l : Called s u serial
  r : Called t v serial
  frame : OffPacket s u
  other : OffPacket t v
  common : Common u v
  value : Value u v

variable {s t : MachineState}

theorem seeds (h : Hash) (l : Port s) (r : Port t) (x : s.pc = pc 94) (y : t.pc = pc 94)
    (eq : Common s t) (base : t.getReg .x4 = s.getReg .x4) :
    ∃ u v, Both h s t u v (s.getReg .x4 + w (256*35)) 24 := by
  obtain ⟨a,b,c⟩ := seed_exact x l h
  obtain ⟨d,e,f⟩ := seed_exact y r h
  rw [base] at e
  have same := seedQ l r eq.header eq.pad eq.low eq.high base
  have ans := reply (s := seed.res.toState s) (t := seed.res.toState t) h
    ⟨l.mode,l.input,l.len,l.output⟩ ⟨r.mode,r.input,r.len,r.output⟩ same
  exact ⟨_,_,a,d,b,e,c,f,eq.move b.mem e.mem,ans.seed_value⟩

theorem pairs (h : Hash) (l : Port s) (r : Port t) (x : s.pc = pc 136) (y : t.pc = pc 136)
    (eq : Common s t) (serial : t.getReg .x28 = s.getReg .x28) (first : Value s t)
    (e16 : t.getReg .x16 = s.getReg .x16) (e17 : t.getReg .x17 = s.getReg .x17)
    (e18 : t.getReg .x18 = s.getReg .x18) :
    ∃ u v, Both h s t u v (s.getReg .x28) 34 := by
  obtain ⟨a,b,c⟩ := pair_exact x l h
  obtain ⟨d,e,f⟩ := pair_exact y r h
  rw [serial] at e
  have same := pairQ l r eq.header eq.pad serial first.low first.mid first.high e16 e17 e18
  have ans := reply (s := pair.res.toState s) (t := pair.res.toState t) h
    ⟨l.mode,l.input,l.len,l.output⟩ ⟨r.mode,r.input,r.len,r.output⟩ same
  exact ⟨_,_,a,d,b,e,c,f,eq.move b.mem e.mem,ans.pair_value first.radix⟩

theorem links (h : Hash) (l : Port s) (r : Port t) (x : s.pc = pc 168) (y : t.pc = pc 168)
    (eq : Common s t) (serial : t.getReg .x28 = s.getReg .x28) (first : Value s t) :
    ∃ u v, Both h s t u v (s.getReg .x28 - 256) 27 := by
  obtain ⟨a,b,c⟩ := link_exact x l h
  obtain ⟨d,e,f⟩ := link_exact y r h
  rw [serial] at e
  have same := linkQ l r eq.header eq.pad serial first.low first.mid first.high
  have ans := reply (s := link.res.toState s) (t := link.res.toState t) h
    ⟨l.mode,l.input,l.len,l.output⟩ ⟨r.mode,r.input,r.len,r.output⟩ same
  exact ⟨_,_,a,d,b,e,c,f,eq.move b.mem e.mem,ans.link_value first.radix⟩

#print axioms seeds
#print axioms pairs
#print axioms links
end Alias29.U2752.Signer.Scan.RingRows.Twin
