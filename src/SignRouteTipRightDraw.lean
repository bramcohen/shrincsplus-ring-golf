import SignRouteTipRight
import SignRouteTipAfterFresh

/-! A left save and a right HASH draw for any lower pair of tips.
Keep the exact HASH charge separate from the ordinary return path. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (FreshTip cut addr lists seekPC leafIndex)
open TopSeek (word Kept AfterZero)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {l : Layer} {j i : Nat} {r u s t z v y x m w f g b c d e q : MachineState}
  {h : Hash} {a : BitVec 256}
open LowerLeaf.All (Available)

theorem Crossed.available (cr : Crossed l j a b c d) (live : Available l u b) :
    Available l u d := by
  constructor
  · intro n hn k hk
    have max : LowerLeaf.count l ≤ 992 := by cases l <;> decide
    refine (cr.fixed _ (.inl ?_)).trans (live.triple n hn k hk)
    rw [LowerLeaf.All.triple_addr (by omega) hk]
    omega
  · intro p lo hi
    have min : 0x800000 ≤ LowerLeaf.bufferBase l := by cases l <;> decide
    exact (cr.fixed _ (.inr (.inr (min.trans lo)))).trans (live.marks p lo hi)

structure RightDraw (h : Hash) (l : Layer) (j : Nat) (a : BitVec 256)
    (b c d e q : MachineState) : Prop where
  cross : Crossed l j a b c d
  kept : Kept d e
  done : Fresh.Reduced h l e q (2*j+1) (leafIndex l (2*j+1))

theorem Siblings.run (h : Hash) (pair : Siblings l j) (ready : LowerFrames.Ready l u s)
    (before : InstalledPair s b j) (root : b.getReg .x6 = 0x92040)
    (empty : Vacant l (addr (2*j)) (lists l (2*j)) a b)
    (parent : TopHash.parent b = addr j) (step : word b (addr j) 24 = 0) :
    ∃ c d e q k, Steps image b k (k+15) e ∧ k ≤ 68 ∧
      Run h e q (blocks l) ∧ RightDraw h l j a b c d e q := by
  obtain ⟨c,d,k,store,bound,cross⟩ := pair.cross empty parent step
  obtain ⟨e,descend,keep,tip⟩ := cross.next ready before root empty
  obtain ⟨q,path,done⟩ := Fresh.run h tip
  refine ⟨c,d,e,q,k+24,?_,by omega,path,cross,keep,done⟩
  rw [show k+24+15 = k+15+24 by omega]
  exact store.trans descend

theorem RightDraw.transfer (right : RightDraw h l j a b c d e q) : Transfer b q := by
  have old := right.cross.transfer
  have new := right.done.transfer
  have mem (p : Word) : e.getMem p = d.getMem p := congrFun right.kept.mem _
  exact ⟨new.base.trans ((right.kept.regs _ (by decide)).trans old.base),
    new.saved.trans ((mem _).trans old.saved),new.count.trans ((mem _).trans old.count),
    fun p hp => (new.frame p hp).trans ((mem _).trans (old.frame p hp))⟩

theorem RightDraw.index (right : RightDraw h l j a b c d e q) :
    e.getMem 0x2008 = b.getMem 0x2008 :=
  (congrFun right.kept.mem _).trans (right.cross.fixed _ (by decide))

theorem RightDraw.available (right : RightDraw h l j a b c d e q)
    (live : Available l u b) : Available l u q :=
  right.done.available ((right.cross.available live).after_seek right.kept)

theorem RightDraw.endpoint (right : RightDraw h l j a b c d e q) (built : Loaded l h r u)
    (live : Available l u b) (index : b.getMem 0x2008 = r.getReg .x11) :
    Fresh.Endpoint h l r u e q (leafIndex l (2*j+1)) :=
  right.done.endpoint built ((right.cross.available live).after_seek right.kept)
    (right.index.trans index)

/-- After the STEP update all later writes are confined to the
packet and reply. -/
theorem RightDraw.mem (right : RightDraw h l j a b c d e q) (p : Word) (hp : Away p) :
    q.getMem p = d.getMem p :=
  (right.done.exit.frame.mem p hp).trans (congrFun right.kept.mem p)

theorem RightDraw.pending (right : RightDraw h l j a b c d e q) :
    word q (addr j) 24 = 1 ∧ word q (addr j) 28 = 0 ∧
      TopSeek.first q (addr (2*j)) = lists l (2*j) ∧
      Payload l q (lists l (2*j)) a := by
  have pair := right.cross.pair
  have size := pair.hi.trans_le (LowerFrames.count_le l)
  have lo := pair.lo
  have p := LowerFrames.addr_nat (j := j) (by omega)
  have left := LowerFrames.addr_nat (j := 2*j) (by omega)
  unfold LowerFrames.base at p left
  have step : (addr j + 24).toNat = (addr j).toNat + 24 := by
    rw [BitVec.toNat_add_of_lt (by change (addr j).toNat + 24 < 2^64; omega)]
    rfl
  have cur := right.mem (addr j + 24) (.inr (by omega))
  have old := (right.mem (addr (2*j)) (.inr (by omega))).trans
    (right.cross.draw.keep _ (by intro eq; rw [eq] at left; omega))
  obtain ⟨low,high,_⟩ := LowerFrames.list_span pair.left.le
  have keep (off : Word) (ho : off.toNat < 32) :
      q.getMem (lists l (2*j) + off) = c.getMem (lists l (2*j) + off) := by
    have added : (lists l (2*j) + off).toNat = (lists l (2*j)).toNat + off.toNat :=
      BitVec.toNat_add_of_lt (by omega)
    exact (right.mem _ (.inr (by omega))).trans
      (right.cross.draw.keep _ (by intro eq; rw [eq] at added; omega))
  have saved := right.cross.saved
  refine ⟨?_,?_,?_,?_,(keep _ (by decide)).trans saved.hi,(keep _ (by decide)).trans saved.links,
    (keep _ (by decide)).trans saved.flags⟩
  · rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,cur]
    exact right.cross.draw.step
  · rw [word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,cur]
    exact right.cross.draw.cursor
  · rw [TopSeek.first,old]; exact saved.start
  · have same : q.getMem (lists l (2*j)) = c.getMem (lists l (2*j)) := by
      simpa using keep 0 (by decide)
    exact same.trans saved.lo

#print axioms Siblings.run
#print axioms RightDraw.transfer
#print axioms RightDraw.available
#print axioms RightDraw.endpoint
#print axioms RightDraw.pending
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
