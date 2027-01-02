import SignPathHandoff

/-! Dispatch all three tree return values reached by the lower
signer calls. The two epilogue instructions restore the link from
the saved control word. A stop rejects and a miss enters the
existing history update and retry proof. -/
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

open OracleComp

structure Return (l : Layer) (s : MachineState) : Prop where
  pc : s.pc = epiloguePC l
  control : s.getReg .x3 = 0xb2000
  link : s.getMem 0xb2000 = resultPC l

theorem Return.handoff (back : Return l s) (hit : s.getReg .x10 = 1) (a : Inputs l r k p s) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 2 + stepBound l r ∧ c ≤ 2 + cycleBound l r ∧
      Handoff l r k p s t := by
  have fromTree := epilogue back.pc back.control back.link
  have args : Inputs l r k p (returned s l) :=
    ⟨a.base,a.bound,a.row,a.cursor,a.room,a.left,a.right,
      ⟨a.trail.child,a.trail.other,a.trail.next⟩,a.table,a.leaf,a.digits⟩
  obtain ⟨t,n,c,run,cap,cc,out⟩ := args.handoff rfl hit
  refine ⟨t,2+n,2+c,fromTree.trans run,by omega,by omega,out.base,out.next.shift rfl,
    out.strip,out.lo,out.hi,out.target,out.nonce,out.cursor,?_,out.frame,out.keep⟩
  cases l <;> exact out.marks

theorem Return.stopped (back : Return l s) (stop : s.getReg .x10 = 4) (h : Hash) (fuel : Nat) :
    evalWithAnswerFn h (Riscv.execute image (fuel+8) s) =
      ⟨.failure,halt (out (returned s l) 0x136c),8,0⟩ := by
  rw [show fuel+8 = fuel+6+2 from rfl,(epilogue back.pc back.control back.link).execute,
    evalWithAnswerFn_map,stopped_failure (l := l) (s := returned s l) rfl stop]
  rfl

variable {entry old : MachineState} {h : Hash} {n b : Nat}
  {mark : Mark} {st : St} {place : Place}

/-- The pending retry state, including both pointer arguments so
that the same data can be carried to a later tree. -/
structure Pending (old : MachineState) (place : Place) (n b : Nat) (s : MachineState) : Prop where
  base : s.getReg .x2 = 0x18d0
  paid : (s.getMem 0x18d8).toNat + b = 26
  index : 0 < b → s.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n)
  row : s.getMem 0x1910 = Bitmap.addr3 place
  pair : s.getMem 0x1918 = Bitmap.addr2 place
  bit : s.getMem 0x1920 = Bitmap.mask place
  keep : ∀ x, RetryWord x ∨ Bitmap.Region x → s.getMem x = old.getMem x

theorem Handoff.pending (done : Handoff l r k p s t) (a : Pending old place n b s) :
    Pending old place n b t := by
  refine ⟨done.base,?_,fun hb => (done.counters 0x18d0 (by decide)).trans (a.index hb),
    (done.counters 0x1910 (by decide)).trans a.row,(done.counters 0x1918 (by decide)).trans a.pair,
    (done.counters 0x1920 (by decide)).trans a.bit,fun x hx => (done.keep x hx).trans (a.keep x hx)⟩
  rw [done.counters 0x18d8 (by decide)]
  exact a.paid

def retryPost (entry : MachineState) (h : Hash) (mark : Mark) (n b : Nat) (st : St)
    (place : Place) (l : Layer) : MachineState → Prop :=
  let a := h (SaltWire.index entry h (2^25 - (n+1)))
  let next : St := ((place,stage l)::st.1,Function.update st.2 (Refresh.pos (2^25) n) a)
  after entry h mark (savedHistory entry h) n b (.retry next)

theorem Return.failed (back : Return l s) (miss : s.getReg .x10 = 0)
    (live : Live entry h mark (savedHistory entry h) (n+1) (b+1) st old)
    (a : Pending old place n b s) :
    Piece image h (retryPost entry h mark n b st place l) s 0 := by
  have ptr : pointers (returned s l) place l := by
    cases l with
    | ht2 => exact a.row
    | ht1 => exact ⟨a.pair,a.bit⟩
    | ht0 => trivial
  obtain ⟨_,tail⟩ := Attached.failed live (l := l) (t := returned s l) rfl miss ptr a.base a.paid a.index a.keep
  exact ⟨_,.steps (epilogue back.pc back.control back.link) tail⟩

/-- A single fixed-hash postcondition for the two possible continuing
outcomes. A stop or exhaustion can close the segment. -/
def continuation (entry : MachineState) (h : Hash) (mark : Mark) (n b : Nat) (st : St)
    (place : Place) (l : Layer) (s t : MachineState) :=
  (s.getReg .x10 = 1 ∧ ∃ r k p, Inputs l r k p s ∧ Handoff l r k p s t) ∨
  (s.getReg .x10 = 0 ∧ retryPost entry h mark n b st place l t)

theorem Return.piece (back : Return l s)
    (live : Live entry h mark (savedHistory entry h) (n+1) (b+1) st old)
    (tag : s.getReg .x10 = 1 ∨ s.getReg .x10 = 0 ∨ s.getReg .x10 = 4)
    (selected : s.getReg .x10 = 1 → ∃ r k p, Inputs l r k p s)
    (pending : s.getReg .x10 = 0 → Pending old place n b s) :
    Piece image h (continuation entry h mark n b st place l s) s 0 := by
  rcases tag with hit|miss|stop
  · obtain ⟨r,k,p,args⟩ := selected hit
    obtain ⟨t,_,_,run,_,_,done⟩ := back.handoff hit args
    exact ⟨_,.steps run (.next (.inl ⟨hit,r,k,p,args,done⟩))⟩
  · exact (back.failed miss live (pending miss)).bind
      (c := 0) (fun _ post => ⟨_,.next (.inr ⟨miss,post⟩)⟩)
  · have closed := stopped_piece (l := l) (s := returned s l) rfl stop h
    obtain ⟨_,tail⟩ := closed.bind (c := 0) (final := continuation entry h mark n b st place l s)
      (fun _ bad => bad.elim)
    exact ⟨_,.steps (epilogue back.pc back.control back.link) tail⟩

end Alias29.U2752.Signer.Scan.Attached
