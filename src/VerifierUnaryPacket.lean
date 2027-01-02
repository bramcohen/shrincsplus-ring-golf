import VerifierUnaryReply

/-! Decrement the live serial, choose the radix, then assemble and
validate all eight words of the unary packet at PC 6992. -/
namespace Alias29.U2752.Verifier.Unary
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run atPart)
open OracleComp
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 750000

open Forward (decrement special packet)

def tag (b : Word) (n : Nat) := b + BitVec.ofNat 64 (256*n)

def extra (lane lim : Word) : Nat := if lane = lim then 1 else 0

def radix (lane lim : Word) : Word := if lane = lim then 135 else 131

def words (hd lane : Word) (x : Node) : Nat → Word
  | 0 => hd
  | 1 => lane
  | 5 => x.lo <<< (63 : Nat)
  | 6 => (x.lo >>> (1 : Nat)) ||| (x.mid <<< (63 : Nat))
  | 7 => (x.mid >>> (1 : Nat)) ||| (x.high <<< (63 : Nat))
  | _ => 0

def query (hd lane : Word) (x : Node) :=
  ShrincsGolfCandidate.S2795.Wire.mkQuery 1 le_rfl (words hd lane x)

/-- The counter is the number of calls remaining. Zero denotes the
fallthrough to the sibling setup. -/
structure Front (s : MachineState) (hd b lim : Word) (n : Nat) (x : Node) : Prop where
  pc : s.pc = if 0 < n then 6928 else 7040
  ports : Ports s hd
  node : Value s x
  normal : s.getReg .x3 = 131
  limit : s.getReg .x24 = lim
  base : s.getReg .x29 = b
  current : s.getReg .x28 = tag b n

structure Call (s : MachineState) (hd lane lim : Word) (x : Node) : Prop where
  pc : s.pc = 6992
  op : fetch image s = some (.base .ECALL)
  ports : Ports s hd
  current : s.getReg .x28 = lane
  degree : s.getReg .x3 = radix lane lim
  request : hashInput s = query hd lane x

private structure Selected (s : MachineState) (hd lane lim : Word) (x : Node) : Prop where
  pc : s.pc = 6940
  ports : Ports s hd
  node : Value s x
  current : s.getReg .x28 = lane
  degree : s.getReg .x3 = radix lane lim

variable {s t u : MachineState} {hd b lim : Word} {x : Node} {n : Nat}

private theorem down (f : Front s hd b lim (n+1) x) :
    s.getReg .x28 + 18446744073709551360#64 = tag b n := by
  rw [f.current,tag,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc b,BitVec.add_assoc,
    show BitVec.ofNat 64 256 + 18446744073709551360#64 = 0#64 from rfl,BitVec.add_zero,tag]

private theorem select (f : Front s hd b lim (n+1) x) :
    let k := 2 + extra (tag b n) lim
    ∃ t, Steps image s k k t ∧ Selected t hd (tag b n) lim x ∧ Keep s t := by
  have r := run 108 2 decrement (by decide) s (f.pc.trans (if_pos (Nat.succ_pos n))) trivial
  have p : (decrement.res.toState s).pc =
      if s.getReg .x28 + 18446744073709551360#64 = s.getReg .x24 then
        6936 else 6940 := by
    simp only [Result.toState_pc,decrement.res,E.eval,BinOp.eval,CmpOp.eval,
      bne_iff_ne,ne_eq,ite_not]
    rfl
  rw [down f, f.limit] at p
  simp only [extra]
  split
  next e =>
    rw [if_pos e] at p
    have q := run 110 1 special (by decide) _ p trivial
    refine ⟨_,r.trans q,⟨rfl,⟨f.ports.mode,f.ports.input,f.ports.len,f.ports.output,
      f.ports.head,f.ports.pad⟩,⟨f.node.lo,f.node.mid,f.node.high⟩,down f,?_⟩,?_,fun _ _ => rfl⟩
    · rw [radix,if_pos e]; rfl
    · intro a ha
      cases a <;> first | exact absurd (by decide) ha | rfl
  next e =>
    rw [if_neg e] at p
    refine ⟨_,r,⟨p,⟨f.ports.mode,f.ports.input,f.ports.len,f.ports.output,
      f.ports.head,f.ports.pad⟩,⟨f.node.lo,f.node.mid,f.node.high⟩,down f,?_⟩,
      SymState.regsPreserved rfl s _,fun _ _ => rfl⟩
    rw [radix,if_neg e]
    exact f.normal

theorem Front.prepare (f : Front s hd b lim (n+1) x) :
    let k := 15 + extra (tag b n) lim
    ∃ t, Steps image s k k t ∧ Call t hd (tag b n) lim x ∧ Keep s t := by
  obtain ⟨u,r,m,a⟩ := select f
  have ok : packet.res.obligs u := by
    simp only [Result.obligs,packet.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,m.ports.input]
    decide
  have st := run 111 14 packet (by decide) u m.pc ok
  have op := symRun_ecall packet (atPart 111 14 (by decide)) u ok rfl
  have keep : Keep u (packet.res.toState u) := by
    refine ⟨SymState.regsPreserved rfl u _,?_⟩
    intro p hp
    apply Result.toState_getMem_frame
    simp only [packet.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro y (rfl|rfl|rfl|rfl|rfl|rfl) <;> rintro rfl <;>
      simp only [Addr.eval,E.eval,m.ports.input] at hp <;> exact absurd hp (by decide)
  have ports := keep.ports m.ports
  dsimp only
  rw [show 15 + extra (tag b n) lim = 2 + extra (tag b n) lim + 13 by omega]
  refine ⟨_,r.trans st,⟨rfl,op,ports,m.current,m.degree,?_⟩,a.trans keep⟩
  apply hashInput_eq_mkQuery _ 4096 1 le_rfl (words hd (tag b n) x)
    ports.input ports.len (by decide) (by decide)
  intro j hj
  simp only [Result.toState_getMem,packet.res,memEval_cons,memEval_nil,
    Addr.eval,E.eval,m.ports.input,m.current,m.node.lo,m.node.mid,m.node.high]
  interval_cases j <;> first | rfl | exact m.ports.head | exact m.ports.pad

end Alias29.U2752.Verifier.Unary
