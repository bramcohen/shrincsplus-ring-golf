import VerifierUnaryPacket

/-! Execute the descending unary loop for the guard and for the
ordinary owner rows. All charges include the last untaken branch. -/
namespace Alias29.U2752.Verifier.Unary
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run atPart)
open OracleComp
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 750000

variable {s t u : MachineState} {hd b lim : Word} {x : Node} {n : Nat}

def edge (h : Hash) (hd lane lim : Word) (x : Node) :=
  decode (h (query hd lane x)) (radix lane lim)

def chain (h : Hash) (hd b lim : Word) : Nat → Node → Node
  | 0, x => x
  | n+1, x => chain h hd b lim n (edge h hd (tag b n) lim x)

def extras (b lim : Word) : Nat → Nat
  | 0 => 0
  | n+1 => extra (tag b n) lim + extras b lim n

theorem tag_zero (b : Word) : tag b 0 = b := by
  change b + 0#64 = _
  rw [BitVec.add_zero]

theorem tag_nat (fit : b.toNat + 256*n < 2^64) : (tag b n).toNat = b.toNat + 256*n := by
  rw [tag, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 256*n < 2^64 by omega), Nat.mod_eq_of_lt fit]

private theorem again (fit : b.toNat + 256*n < 2^64) :
    (if b.ult (tag b n) then 6928 else 7040 : Word) =
      (if 0 < n then 6928 else 7040) := by
  rw [BitVec.ult,tag_nat fit]
  simp only [decide_eq_true_eq]
  split <;> split <;> first | rfl | omega

theorem Call.valid {lane : Word} (c : Call s hd lane lim x) :
    hashArgumentsValid s = true := by
  rw [hashArgumentsValid,c.ports.input,c.ports.len,c.ports.output]
  decide

/-- The answer can be arbitrary here. The next PC depends only on the
counter, including when that counter has just reached zero. -/
theorem Call.reply (c : Call s hd (tag b n) lim x)
    (base : s.getReg .x29 = b) (limit : s.getReg .x24 = lim)
    (fit : b.toNat + 256*n < 2^64) (a : BitVec 256) :
    ∃ t, Steps image (writeHash s a) 11 14 t ∧
      Front t hd b lim n (decode a (radix (tag b n) lim)) ∧ Keep s t := by
  obtain ⟨w,k⟩ := written c.ports.output a
  have start : (writeHash s a).pc = 6996 := by
    change s.pc + 4 = _
    rw [c.pc]; rfl
  obtain ⟨t,steps,pc,node,r,y,k',_⟩ := consume start (k.ports c.ports).output
    (show (writeHash s a).getReg .x3 = _ from c.degree) w
  have keep := k.trans k'
  refine ⟨t,steps,⟨?_,keep.ports c.ports,node,r,(keep.regs _ (by decide)).trans limit,
    (keep.regs _ (by decide)).trans base,y.trans c.current⟩,keep⟩
  rw [show (writeHash s a).getReg .x29 = b from base,
      show (writeHash s a).getReg .x28 = tag b n from c.current,again fit] at pc
  exact pc

theorem Front.step (f : Front s hd b lim (n+1) x)
    (fit : b.toNat + 256*n < 2^64) (h : Hash) :
    let delta := extra (tag b n) lim
    ∃ t, Run h s t (27+delta) (29+delta) 1 ∧
      Front t hd b lim n (edge h hd (tag b n) lim x) ∧ Keep s t := by
  obtain ⟨u,st,c,k⟩ := f.prepare
  have hr := Run.hash h c.op c.ports.mode c.valid (by rw [c.request]; rfl)
  rw [c.request] at hr
  obtain ⟨t,after,node,keep⟩ := c.reply ((k.regs _ (by decide)).trans f.base)
    ((k.regs _ (by decide)).trans f.limit) fit (h (query hd (tag b n) x))
  have path := ((Run.steps h st).trans hr).trans (Run.steps h after)
  dsimp only
  refine ⟨t,?_,node,k.trans keep⟩
  rw [show 27 + extra (tag b n) lim = 15 + extra (tag b n) lim + 1 + 11 by omega,
      show 29 + extra (tag b n) lim = 15 + extra (tag b n) lim + 0 + 14 by omega]
  exact path

/-- One HASH per lane. Compare against the actual x24 even on a later
row. Only a matching serial executes the ADDI at PC 6936. -/
theorem Front.loop (f : Front s hd b lim n x)
    (fit : b.toNat + 256*n < 2^64) (h : Hash) :
    ∃ t, Run h s t (27*n+extras b lim n) (29*n+extras b lim n) n ∧
      Front t hd b lim 0 (chain h hd b lim n x) ∧ Keep s t := by
  induction n generalizing s x with
  | zero => exact ⟨s,Run.steps h (Steps.refl s),f,Keep.refl s⟩
  | succ n ih =>
    obtain ⟨u,a,f',k⟩ := f.step (by omega) h
    obtain ⟨t,r,q,m⟩ := ih f' (by omega)
    refine ⟨t,?_,q,k.trans m⟩
    rw [extras, show 27*(n+1)+(extra (tag b n) lim + extras b lim n) =
       27+extra (tag b n) lim+(27*n+extras b lim n) by omega,
      show 29*(n+1)+(extra (tag b n) lim + extras b lim n) =
       29+extra (tag b n) lim+(29*n+extras b lim n) by omega,
      Nat.add_comm n 1]
    exact a.trans r

end Alias29.U2752.Verifier.Unary
