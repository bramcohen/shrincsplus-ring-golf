import ReaderPassingCalls2752
import VerifierGuard2752

/-! Calls in the ordinary decrement loop and at the exceptional guard lane.
See ReaderPassingQueries2752. -/
namespace Alias29.U2752.Verifier.Unary
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open Forward (header serial firstQuery firstRadix)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000
attribute [local irreducible] Forward.item serial

variable {s t : MachineState} {hd b lim : Word} {x : Node} {n : Nat}

def laneCalls (h : Hash) (hd b lim : Word) : Nat → Node → List Query
  | 0, _ => []
  | n+1, x => query hd (tag b n) x :: laneCalls h hd b lim n (edge h hd (tag b n) lim x)

def ordinaryCalls (h : Hash) (hd b : Word) : Nat → Node → List Query
  | 0, _ => []
  | n+1, x => query hd (tag b n) x ::
      ordinaryCalls h hd b n (decode (h (query hd (tag b n) x)) 131)

theorem laneCalls_below (bound : b.toNat + 256*n ≤ lim.toNat) (h : Hash) (hd : Word)
    (x : Node) : laneCalls h hd b lim n x = ordinaryCalls h hd b n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have ne : tag b n ≠ lim := by
      have := lim.isLt
      intro e
      have eq := congrArg BitVec.toNat e
      rw [tag_nat (by omega)] at eq
      omega
    rw [laneCalls,ordinaryCalls,edge,radix,if_neg ne,ih (by omega)]

theorem Front.calls (f : Front s hd b lim n x)
    (fit : b.toNat + 256*n < 2^64) (h : Hash) :
    ∃ t, PrefixCalls h image s t (laneCalls h hd b lim n x) ∧
      Front t hd b lim 0 (chain h hd b lim n x) ∧ Keep s t := by
  induction n generalizing s x with
  | zero => exact ⟨s,steps_calls h (Steps.refl s),f,Keep.refl s⟩
  | succ n ih =>
    obtain ⟨u,st,c,k⟩ := f.prepare
    have call := hash_calls h c.op c.ports.mode c.valid
    rw [c.request] at call
    obtain ⟨v,after,node,keep⟩ := c.reply ((k.regs _ (by decide)).trans f.base)
      ((k.regs _ (by decide)).trans f.limit) (by omega) (h (query hd (tag b n) x))
    obtain ⟨t,rest,done,lastKeep⟩ := ih node (by omega)
    exact ⟨t,(steps_calls h st).trans (call.trans ((steps_calls h after).trans rest)),
      done,k.trans (keep.trans lastKeep)⟩

theorem Front.ordinary_calls (f : Front s hd b lim n x)
    (bound : b.toNat + 256*n ≤ lim.toNat) (h : Hash) :
    ∃ t, PrefixCalls h image s t (ordinaryCalls h hd b n x) ∧
      Front t hd b lim 0 (ordinary h hd b n x) ∧ Keep s t := by
  obtain ⟨t,r,e,k⟩ := f.calls (Nat.lt_of_le_of_lt bound lim.isLt) h
  rw [laneCalls_below bound] at r
  rw [(before_limit bound h hd x).2] at e
  exact ⟨t,r,e,k⟩

def guardCalls (h : Hash) (s : MachineState) :=
  firstQuery s :: ordinaryCalls h (header s) (serial s) (digit s+12)
    (decode (h (firstQuery s)) (firstRadix s))

theorem guard_calls (hp : s.pc = 6496) (ok : digit s ≤ 22) (h : Hash) :
    ∃ t v, Forward.Guard s t ∧ Done h s v ∧ Keep t v ∧
      PrefixCalls h image s v (guardCalls h s) := by
  obtain ⟨t,_,p,_,_,g⟩ := Forward.to_guard hp
  have fit : (serial s).toNat + 256*count s < 2^64 := by
    have := serial_room s
    unfold count
    omega
  obtain ⟨v,r,f,k⟩ := (initial g).calls fit h
  rw [(guard_chain ok h).2] at f
  rw [show count s = digit s+12+1 from rfl,laneCalls,first_tag,edge,first_query,
    first_degree,laneCalls_below (below_mark ok)] at r
  exact ⟨t,v,g,f,k,(steps_calls h p).trans r⟩

#print axioms laneCalls_below
#print axioms Front.calls
#print axioms Front.ordinary_calls
#print axioms guard_calls
end Alias29.U2752.Verifier.Unary
