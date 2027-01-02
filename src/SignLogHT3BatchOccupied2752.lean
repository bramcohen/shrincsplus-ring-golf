import HT3LoopBatchLinks2752
import SignTopTokens
import SignSaveTopStep

set_option maxRecDepth 8500
set_option maxHeartbeats 1650000
namespace Alias29.U2752.SignerLog.HT3Walk
open Alias29.U2752.HT3
open Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel
section
open TopBatch (Items w small)
open TopHash (start slot)
variable {im : Image} {b : Word} {s t : MachineState} {g : HT3.Loop.Layout}
variable {p m n i j : Nat} {xs : Items} {a : BitVec 256}

def bounded (s : MachineState) (x : Word) : Prop :=
  (Signer.TopTokens.child (s.getMem x) (s.getMem (x+8))).toNat < 131 * 2^120

private theorem replyBound (a : BitVec 256) :
    (Signer.TopTokens.child (a.extractLsb' 0 64) (TopHash.high a)).toNat < 131 * 2^120 := by
  have bound : (TopHash.mid a).toNat < 2^56 := by
    rw [TopHash.mid, bv_shl_shr_toNat _ 8 (by decide)]; exact Nat.mod_lt _ (by decide)
  have dig : (TopHash.digit a).toNat = (a.extractLsb' 128 64).toNat % 131 := rfl
  have small : (TopHash.digit a).toNat <<< 56 < 2^64 := by rw [dig,Nat.shiftLeft_eq]; omega
  rw [Signer.TopTokens.child,BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt (a.extractLsb' 0 64).isLt,Nat.shiftLeft_eq,
    TopHash.high,BitVec.or_comm,BitVec.toNat_or,BitVec.toNat_shiftLeft,
    Nat.mod_eq_of_lt small,nat_lor_eq_add_of_shift bound,dig]
  omega

theorem appendedWords (live : Live g p m n s xs i j) (h : Bounds g p m)
    (out : Matched.Appended b s t a n m) :
    (∀ k < n, ∀ d : Word, d.toNat ≤ 16 →
      t.getMem (w (g.a+32*k)+d) = s.getMem (w (g.a+32*k)+d)) ∧
    bounded t (w (g.a+32*n)) := by
  obtain ⟨table,pos,sep⟩ := live.table h
  have hi := g.array.2
  have apart : (slot s).toNat+32 ≤ (TopCombine.used s).toNat := by
    have := live.cur.valid.2
    rw [pos,live.cur.ready.position,small (by omega),small (by omega)]
    unfold TopBatch.Next.Layout.pos; omega
  have record := (out.fields table apart).1
  refine ⟨fun k lt d width => ?_,by rw [bounded,← pos,record.lo,record.hi]; exact replyBound _⟩
  have first : start s = w g.a := by
    have := g.frame.2.2; have := g.children.2; have := g.slots.2
    rw [startRead s _ h.aligned.1 (by omega) live.cur.ready.ctl.frame,
      live.cur.ready.data.start]
  rw [show w (g.a+32*k) = Matched.old s k by rw [Matched.old,first,bv_ofNat_add]]
  exact appendPayload table out apart lt d width
end
section
open TopBatch (Items w small)
variable {im : Image} {b : Word} {s t u v : MachineState} {g : HT3.Loop.Layout}
variable {p m n i j k : Nat} {xs ys : Items} {c : ExecCost} {a : BitVec 256}

open Signer.Scan.Attached.Route.LowerCall.Batch (mem_of_halves)

def payloadOffset (d : Word) := d = 0 ∨ d = 8 ∨ d = 16

theorem payloadOffset.le {d : Word} (hd : payloadOffset d) : d.toNat ≤ 16 := by
  rcases hd with rfl|rfl|rfl <;> decide

theorem wordBounds (h : Bounds g p m) (lt : k < g.r+g.cap)
    {d : Word} (hd : payloadOffset d) :
    g.a ≤ (w (g.a+32*k)+d).toNat ∧ (w (g.a+32*k)+d).toNat%8 = 0 ∧
      (w (g.a+32*k)+d).toNat+8 ≤ g.d := by
  have := h.space
  have := h.aligned.2
  have := g.array.2
  have pos : (w (g.a+32*k)).toNat = g.a+32*k := small (by omega)
  have width := hd.le
  have al : d.toNat%8 = 0 := by rcases hd with rfl|rfl|rfl <;> decide
  rw [BitVec.toNat_add_of_lt (by omega),pos]
  omega

structure Payloads (g : HT3.Loop.Layout) (src s : MachineState) (n : Nat) : Prop where
  count : g.r ≤ n ∧ n ≤ g.r+g.cap
  old : ∀ k < g.r, ∀ d, payloadOffset d →
    s.getMem (w (g.a+32*k)+d) = src.getMem (w (g.a+32*k)+d)
  fresh : ∀ k, g.r ≤ k → k < n → bounded s (w (g.a+32*k))

variable {src : MachineState}

theorem Payloads.move (a : Payloads g src s n)
    (same : ∀ k < n, ∀ d, payloadOffset d →
      t.getMem (w (g.a+32*k)+d) = s.getMem (w (g.a+32*k)+d)) : Payloads g src t n := by
  refine ⟨a.count,fun k lt d hd => (same k (lt_of_lt_of_le lt a.count.1) d hd).trans
    (a.old k lt d hd),?_⟩
  intro k lo lt
  have first := same k lt 0 (.inl rfl)
  rw [add_zero] at first
  rw [bounded,first,same k lt 8 (.inr (.inl rfl))]
  exact a.fresh k lo lt

theorem Payloads.append (r : Payloads g src s n) (h : Bounds g p m)
    (live : Live g p m n s xs i j) (out : Matched.Appended b s u a n m) :
    Payloads g src u (n+1) := by
  obtain ⟨prior,added⟩ := appendedWords live h out
  have prev : Payloads g src u n := r.move (fun k lt d hd => prior k lt d hd.le)
  have := live.cur.room
  have := live.limit
  have := r.count.1
  refine ⟨⟨by omega,by omega⟩,prev.old,?_⟩
  intro k lo lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with old | rfl
  · exact prev.fresh k lo old
  · exact added

theorem payloadHistory (tr : History im b g p m n s xs t ys c)
    (code : Matched.Blocks im b) (h : Bounds g p m) (r : Payloads g src s n) :
    Payloads g src t (n+c.blocks) := by
  have := g.frame.2.2
  have := g.children.2
  have := g.array.2
  induction tr with
  | finish _ _ _ _ done =>
    apply r.move
    intro k lt d hd
    obtain ⟨pos,_,hi⟩ := wordBounds h (lt_of_lt_of_le lt r.count.2) hd
    exact done.mem _ (by omega) (.inl hi)
  | turn pc live run act rest ih =>
    obtain ⟨_,_,turn⟩ := turn_replay code pc live run act rest
    simp only [ExecCost.add,Nat.zero_add]
    apply ih
    apply r.move
    intro k lt d hd
    obtain ⟨pos,al,hi⟩ := wordBounds h (lt_of_lt_of_le lt r.count.2) hd
    refine mem_of_halves ⟨al,by omega⟩ ?_ ?_
    all_goals exact turn.frame _ ⟨by omega,by omega⟩ (by omega) (by omega)
  | insert _ live _ _ _ _ saved _ _ ih =>
    simp only [ExecCost.add,Nat.zero_add,← Nat.add_assoc]
    exact ih (r.append h live saved)
end
section
open TopBatch (Items read w)
open TopCombine (loc)
variable {im : Image} {b : Word} {s t u v : MachineState} {g : HT3.Loop.Layout}
variable {p m n i j k : Nat} {xs ys : Items} {c : ExecCost} {a : BitVec 256}

theorem batchPayloads (code : Matched.Blocks im b) (pc : s.pc = loc b 300)
    (input : HT3.Loop.Input g p m s) (batch : HT3.Loop.Batch im b g p m s t ys c) :
    Payloads g s t (g.r+c.blocks) := by
  obtain ⟨u,_,st,tr,rfl⟩ := batch.trace
  obtain ⟨v,init,_,mem,_⟩ := begin_batch code pc input
  have same : u = v := by
    have e := congrArg (evalWithAnswerFn (fun _ => 0)) ((st.execute 0).symm.trans (init.execute 0))
    rw [show Riscv.execute im 0 u = pure _ from rfl,show Riscv.execute im 0 v = pure _ from rfl,
      map_pure,map_pure] at e
    exact congrArg Execution.state e
  subst v
  have := g.frame.2.1
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  simp only [ExecCost.add,Nat.zero_add]
  refine payloadHistory tr code input.toBounds ⟨⟨le_rfl,by omega⟩,?_,fun _ lo lt => by omega⟩
  intro k lt d hd
  obtain ⟨pos,_,_⟩ := wordBounds (k := k) input.toBounds (by omega) hd
  refine (congrFun mem _).trans ?_
  exact TopBatch.mem_other _ _ (n := g.f+44) ⟨by omega,by omega⟩ _ (by omega)

private theorem ptrOfRead {v : Word} {j z : Nat}
    (eq : extractWord32 v j = (w (read s z)).truncate 32) :
    Signer.SaveTop.ptr v j = w (read s z) := by
  have bound : read s z < 2^32 := (s.getWord32 (w z)).isLt
  have pos : (w (read s z)).toNat = read s z := by
    rw [TopBatch.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [Signer.SaveTop.ptr,eq,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
    BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,pos,Nat.mod_eq_of_lt bound]

theorem batchOccupied {cc : ExecCost} (code : HT3.Matched.Blocks im b)
    (pc : s.pc = TopCombine.loc b 300) (input : HT3.Loop.Input g p m s)
    (batch : HT3.Loop.Batch im b g p m s t ys cc) (i : Nat) (hi : i < g.r+cc.blocks) :
    let x := TopBatch.w (g.a+32*i)
    (i < g.r → ∀ k : Word, k = 0 ∨ k = 8 ∨ k = 16 →
      t.getMem (x+k) = s.getMem (x+k)) ∧
    (g.r ≤ i → ∃ l < g.m, ∃ r < g.n,
      (Signer.TopTokens.child (t.getMem x) (t.getMem (x+8))).toNat < 131 * 2^120 ∧
      Signer.SaveTop.ptr (t.getMem (x+16)) 0 = TopBatch.w (TopBatch.read s (g.row l)) ∧
      Signer.SaveTop.ptr (t.getMem (x+16)) 1 = TopBatch.w (TopBatch.read s (g.col r))) := by
  have r := batchPayloads code pc input batch
  refine ⟨r.old i,?_⟩
  intro lo
  have links := ((batch.linked code pc input).links i hi).resolve_left
    (fun old => Nat.not_lt_of_le lo old.1)
  obtain ⟨⟨l,hl,left⟩,⟨j,hj,right⟩⟩ := links
  exact ⟨l,hl,j,hj,r.fresh i lo hi,ptrOfRead left,ptrOfRead right⟩
end
#print axioms batchPayloads
#print axioms batchOccupied
end Alias29.U2752.SignerLog.HT3Walk
