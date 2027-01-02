import SignOwnerPrefixInsert

/-! Finish the left prefix at any owner height. A failed scan
consumes one half-step. A hit inserts one record using one HASH.
Either action decreases a sum of two natural-number measures. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open TopBatch (w read small)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

variable {s t u : MachineState} {h : Tree} {i : Nat} {p : Word}

variable {l : HT3.Loop.Layout} {r n j : Nat} {q : Hash}

def remaining (l : HT3.Loop.Layout) (i : Nat) := (2^21-i)+(l.cap-l.r)

def cost (l : HT3.Loop.Layout) := (2^21+46)+(7*l.cap+67)

variable {b c : Nat}

structure Done (h : Tree) (l : HT3.Loop.Layout) (r : Nat) (s t : MachineState) (b : Nat) : Prop where
  frame : Frame l s t
  capacity : l.r+b ≤ l.cap
  endAt : ∃ d, Last h d 0x101040 128 r t ∧
    d.a = l.a ∧ d.d = l.d ∧ d.cap = l.cap ∧ d.r = l.r+b

structure Next (h : Tree) (l : HT3.Loop.Layout) (r i : Nat)
    (s t : MachineState) (b : Nat) : Prop where
  frame : Frame l s t
  pc : t.pc = h.seek
  continueAt : ∃ d j, Active h d r j t ∧ d.a = l.a ∧ d.d = l.d ∧ d.cap = l.cap ∧
    d.r = l.r+b ∧ remaining d j < remaining l i

theorem pulse (pc : s.pc = h.seek) (a : Active h l r i s) (hash : Hash) :
    ∃ t b c, OwnerLoop.Run hash s t b c ∧ c ≤ cost l ∧
      (Done h l r s t b ∨ Next h l r i s t b) := by
  obtain ⟨v,k,st,cap,result⟩ := turn pc a.state
  have pre := OwnerLoop.Run.steps hash st
  rcases result with ⟨here,keep,ptr⟩|⟨room,lt,frame,decision⟩
  · have change : Change s v := ⟨keep.regs,ptr,fun x _ => congrFun keep.mem x⟩
    have row := a.state.move keep ptr
    have current := a.changed change row.step row.bound row.cursor
    exact ⟨v,0,k,pre,by unfold cost; omega,
      .inl ⟨change.frameOf,a.count,l,current.last_input here,rfl,rfl,rfl,rfl⟩⟩
  have space := a.room room
  cases decision with
  | advance here step zero =>
    have current := a.changed frame step lt (.inl zero)
    exact ⟨v,0,k,pre,by unfold cost; omega,
      .inr ⟨frame.frameOf,here,l,i+1,current,rfl,rfl,rfl,rfl,by unfold remaining; omega⟩⟩
  | pair here step cursor left right =>
    have current := a.changed frame step lt.le (.inr ⟨cursor,lt⟩)
    obtain ⟨t,d,run,lim,_,next,moved,live⟩ := insert current space here left right hash
    refine ⟨t,1,k+d,pre.trans run,by unfold cost; omega,
      .inr ⟨frame.frameOf.trans moved rfl rfl,next,_,i,live,rfl,rfl,rfl,rfl,?_⟩⟩
    change (2^21-i)+(l.cap-(l.r+1)) < (2^21-i)+(l.cap-l.r)
    omega

private theorem finish_aux (hash : Hash) (fuel : Nat)
    (pc : s.pc = h.seek) (a : Active h l r i s) (limit : remaining l i ≤ fuel) :
    ∃ t b c, OwnerLoop.Run hash s t b c ∧ c ≤ cost l*(fuel+1) ∧ Done h l r s t b := by
  induction fuel using Nat.strong_induction_on generalizing s l i with
  | h fuel ih =>
    obtain ⟨v,b,c,path,cap,done|more⟩ := pulse pc a hash
    · exact ⟨v,b,c,path,by rw [Nat.mul_succ]; omega,done⟩
    obtain ⟨d,j,live,start,stop,size,n,lt⟩ := more.continueAt
    obtain ⟨t,k,f,run,time,out⟩ := ih (remaining d j) (by omega) more.pc live le_rfl
    have next : cost d = cost l := by rw [cost,cost,size]
    rw [next] at time
    have total := Nat.mul_le_mul_left (cost l) (show remaining d j+1 ≤ fuel by omega)
    have room := out.capacity
    obtain ⟨final,exit,first,last,caps,rows⟩ := out.endAt
    refine ⟨t,_,_,path.trans run,by rw [Nat.mul_succ]; omega,
      more.frame.trans out.frame start stop,by omega,
      final,exit,first.trans start,last.trans stop,caps.trans size,by omega⟩

theorem finish (pc : s.pc = h.seek) (a : Active h l r i s) (hash : Hash) :
    ∃ t b c, OwnerLoop.Run hash s t b c ∧ c ≤ cost l*(remaining l i+1) ∧ Done h l r s t b :=
  finish_aux hash _ pc a le_rfl

/-- Run through prefix completion and the final batch. Each charge
counts one insertion. The two lists need at most the unfilled part
of the first allocation plus one complete second allocation. -/
theorem to_root (pc : s.pc = h.seek) (a : Active h l r i s) (hash : Hash) :
    ∃ t b, RingRows.Run hash s t b ∧ b ≤ (l.cap-l.r)+l.cap ∧ Ready h t := by
  obtain ⟨u,_,_,path,_,out⟩ := finish pc a hash
  obtain ⟨d,last,_,_,cap,_⟩ := out.endAt
  obtain ⟨t,_,_,_,tail,done,_,ready⟩ := Batch.ready last hash
  have pre := path.replay (R := RingRows.Run hash)
    RingRows.Run.steps RingRows.Run.hash RingRows.Run.trans
  have := out.capacity
  have := done.count
  exact ⟨t,_,pre.trans tail,by omega,ready⟩

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
