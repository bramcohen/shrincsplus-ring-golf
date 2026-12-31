import VerifierGuardLanes
import VerifierRing2752
namespace Alias29.U2752.Verifier.Unary
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run atPart)
open OracleComp
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 750000
open Forward (header serial firstQuery firstRadix)
open ShrincsGolfCandidate.S2795.Wire (mkQuery query_word unpackWord)
attribute [local irreducible] Forward.item serial
variable {s t u v : MachineState}
abbrev Done (h : Hash) (s v : MachineState) : Prop :=
 Front v (header s) (serial s) (mark s) 0 (result h s)
theorem Done.pc {h : Hash} (d : Done h s v) : v.pc = 7040 :=
 Front.pc d |>.trans (if_neg (by decide))
theorem guard (g : Forward.Guard s t) (ok : digit s ≤ 22) (h : Hash) :
  ∃ v, Run h t v (27*count s+bonus s) (29*count s+bonus s) (count s) ∧
    Done h s v ∧ Keep t v := by
 have fit : (serial s).toNat + 256*count s < 2^64 := by
  have := serial_room s
  unfold count
  omega
 obtain ⟨v,p,f,k⟩ := (initial g).loop fit h
 obtain ⟨d,x⟩ := guard_chain ok h
 rw [d] at p
 rw [x] at f
 exact ⟨v,p,f,k⟩
theorem saved (g : Forward.Guard s t) (k : Keep t v) (i : Nat) (hi : i < 46) :
  v.getMem (Forward.slot i) = Forward.item s i := by
 rw [k.mem _ (.inr (.inr (.inr (by rw [Forward.slot_nat hi]; omega)))),g.saved i hi]
theorem outside (g : Forward.Guard s t) (k : Keep t v)
  (p : Word) (hp : p.toNat < 4096 ∨ 4192 ≤ p.toNat)
  (rows : p.toNat < 5184 ∨ 5552 ≤ p.toNat) : v.getMem p = s.getMem p := by
 have safe : Safe p := hp.imp_right fun high => .inr (.inr high)
 rw [k.mem p safe]
 apply g.frame.away le_rfl p _ _ rows <;> rintro rfl <;> exact absurd hp (by decide)
theorem from_ring (hp : s.pc = 6496) (ok : digit s ≤ 22) (h : Hash) :
  ∃ t v k, Forward.Guard s t ∧ Done h s v ∧ Keep t v ∧ 918 ≤ k ∧ k ≤ 1010 ∧
    Run h s v (k+(27*count s+bonus s)) (k+(29*count s+bonus s)) (count s) := by
 obtain ⟨t,k,p,lo,hi,g⟩ := Forward.to_guard hp
 obtain ⟨v,path,f,m⟩ := guard g ok h
 have run := (Run.steps h p).trans path
 rw [Nat.zero_add] at run
 exact ⟨t,v,k,g,f,m,lo,hi,run⟩
#print axioms guard
#print axioms from_ring
end Alias29.U2752.Verifier.Unary
