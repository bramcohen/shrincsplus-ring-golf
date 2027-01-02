import HT3LaunchRetry2752
import HT3LaunchOffer2752

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
section
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open LeafMark (Mode Runs)
variable {m : Mode} {h : Hash} {s o t u v x z y : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

theorem Decision64.saved (d : Decision64 m h s t u v x z)
    (b : SecondInsertion m h s o t u) (old : SavedDraw o) : SavedDraw z := by
  obtain ⟨_,_,_,_,_,_,earlier,_,asc,_,_,_,_,_,_,down,_⟩ := d.before.seek.trace
  apply old.move
  intro q hq
  refine (d.compared.keep q ?_).trans ((d.before.group.preserved.keep q ?_ ?_ ?_).trans
    ((congrFun down.mem q).trans ((asc.keep q ?_).trans
      ((earlier.join.keep q ?_ ?_ (.inr ?_) (.inl ?_)).trans
        (b.keep q ?_ ?_ (.inl ?_))))))
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl <;> first | decide | unfold fourthSafe; decide

structure Prepared (m : Mode) (h : Hash) (s x z : MachineState) : Prop where
  saved : SavedDraw z
  marks : ∀ q, Retained.Bank q → z.getMem q = s.getMem q
  trace : ∃ o t u v k, FourthSeek m h s o k ∧ SecondInsertion m h s o t u ∧
    Decision64 m h s t u v x z

theorem prepare (r : Loaded m h seed ra sp s) :
    ∃ x z k, Runs m h s z (1267+k) (3178+k) 13 ∧ k ≤ 30 ∧ Prepared m h s x z := by
  obtain ⟨o,k,front,le,old,a⟩ := r.fourth_seek_saved
  obtain ⟨t,u,right,b⟩ := a.second_insert r
  obtain ⟨v,up,fifth⟩ := b.fifth a r
  obtain ⟨x,z,path,d⟩ := decide64 fifth r
  have run := LeafAll.join (LeafAll.join front right) (LeafAll.join up path)
  refine ⟨x,z,k,LeafAll.price_eq run (by omega) (by omega) rfl,le,d.saved b old,?_,o,t,u,v,k,a,b,d⟩
  intro q bank
  exact (d.marks q bank).trans ((fifth.marks q bank).trans
    ((b.marks q bank).trans (a.marks q bank)))

def renewed := (addr 256+24) :: refillWrites

structure Reload (m : Mode) (s z y : MachineState) : Prop
    extends Seeking m s y renewed 512 where
  step : word y (addr 256) 24 = 2
  cursor : word y (addr 256) 28 = 0
  right : word y (addr 513) 0 = 0x4bbcb8
  keep : ∀ q, q ≠ addr 128+24 → q ≠ addr 256+24 → y.getMem q = z.getMem q
  trace : ∃ p q, Steps m.image z 66 66 p ∧ Retry m s z p ∧ SavedDraw p ∧
    Steps m.image p 30 30 q ∧ Drained m s p q refillWrites 256 ∧
    Steps m.image q 18 18 y ∧ Kept q y

theorem Prepared.reload (a : Prepared m h s x z) (r : Loaded m h seed ra sp s)
    (miss : label x 0x3c5790 ≠ label x 0x3c3030) :
    ∃ y, Steps m.image z 114 114 y ∧ Reload m s z y := by
  obtain ⟨_,_,_,_,_,f,b,d⟩ := a.trace
  obtain ⟨p,up,retry⟩ := d.retry r f b miss
  have saved : SavedDraw p := a.saved.move (fun q hq =>
    retry.keep q (by rintro rfl; exact absurd hq (by decide)))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,par⟩ := r.trace
  have start : word p (addr 512) 0 = 0x4bbb50 := by
    rw [← first_eq,first,retry.live.keep _ (by decide) (by decide) (by unfold refillWrites; decide)]
    exact par.start
  obtain ⟨q,drain,advance⟩ := retry.row.drain retry.toSeeking saved.step
    (by rw [saved.cursor,start]; rfl) (by rw [saved.cursor]; decide)
    (by rw [saved.right]; unfold Span; decide)
  obtain ⟨y,last,next,kept⟩ := advance.down retry.row
  have changed (i : Word) (ne : i ≠ addr 256+24) : y.getMem i = p.getMem i :=
    (congrFun kept.mem i).trans (advance.keep i ne)
  refine ⟨y,(up.trans drain).trans last,next,?_,?_,?_,
    fun i one two => (changed i two).trans (retry.keep i one),p,q,up,retry,saved,drain,advance,last,kept⟩
  · rw [word,MachineState.getMem,kept.mem]; exact advance.step
  · rw [word,MachineState.getMem,kept.mem]; exact advance.cursor
  · rw [word,changed _ (by decide)]; exact saved.right
end
section
open ShrincsGolf RiscvZkvm.Rv64
open LeafMark (Mode)
variable {m : Mode} {h : Hash} {s z y u v : MachineState}
  {seed : BitVec 128} {ra sp : Word}

theorem Reload.tip (a : Reload m s z y) (r : Loaded m h seed ra sp s) :
    AppendTip m y 512 0x4bbb50 0x4bbb70 1 ∧
      TopHash.triple y = 0x80000 ∧ TopHash.header y = 0x3100 := by
  obtain ⟨ref,_,_,ports,x,f,heap,mem⟩ := a.live.installed r a.link
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,par⟩ := r.trace
  have old := a.live.keep (addr 512) (by decide) (by decide) (by unfold renewed; decide)
  have node := heap.readback 512 (by decide) (by decide)
  have get (off : Nat) := live_word mem 512 off (by decide)
  have triple : TopHash.triple y = 0x80000 := by
    rw [TopHash.triple,a.frame]
    exact (get 40 (by unfold untouched renewed; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (node.triple (by decide)))
  have parent : TopHash.parent y = addr 256 := by
    rw [TopHash.parent,a.frame]
    exact (get 20 (by unfold untouched renewed; decide)).trans
      (congrArg (BitVec.zeroExtend 64) node.parent)
  have slot : TopHash.slot y = 0x4bbb70 := by
    apply BitVec.eq_of_toNat_eq
    rw [TopHash.slot,a.frame,old,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)]
    exact par.finish
  have span : TopHash.Span (y.getReg .x4) 64 := by rw [a.frame]; constructor <;> decide
  refine ⟨⟨a.pc,a.frame,a.mode,by rw [a.frame,ref]; decide,?_,?_,parent,?_,?_,slot,by decide,
    by unfold slotOK; decide,by unfold slotOK; decide,by decide,⟨ports,span,?_⟩,⟨span,?_,?_,?_,?_⟩⟩,triple,?_⟩
  · rw [field,a.frame]
    exact (get 16 (by unfold untouched renewed; decide)).trans (congrArg (BitVec.zeroExtend 64) node.left)
  · have endEq : field y 4 = 0x4bbb70 := by
      change (extractWord32 (y.getMem (y.getReg .x4 + 0#64)) 1).zeroExtend 64 = _
      rw [BitVec.add_zero]; exact slot
    rw [endEq,field,a.frame,(get 8 (by unfold untouched renewed; decide)).trans
      (congrArg (BitVec.zeroExtend 64) node.limit)]
    decide +kernel
  · rw [TopHash.modulus,parent]
    exact (live_word mem 256 12 (by decide) (by unfold untouched renewed; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (heap.readback 256 (by decide) (by decide)).modulus)
  · rw [TopHash.start,a.frame,old]; exact par.start
  · rw [triple]; constructor <;> decide
  · rw [parent]; constructor <;> decide
  · rw [slot]; constructor <;> decide
  · rw [a.frame,slot]; decide
  · rw [parent,slot]; decide
  · rw [TopHash.header,a.frame,mem _ (by unfold untouched renewed; decide)]
    exact node.header

def reloadWords (s : MachineState) : Nat → Word
  | 0 => 0x3100 ||| (1 <<< (33 : Nat)) ||| (s.getMem 0x80010 <<< (40 : Nat)) |||
      (s.getMem 0x80028 <<< (41 : Nat)) ||| (s.getMem 0x80040 <<< (42 : Nat))
  | 1 => s.getMem 0x2008
  | i+2 => FirstEntry.words s (i+2)

theorem Reload.words (a : Reload m s z y) (r : Loaded m h seed ra sp s) :
    TopHash.tipWords y = reloadWords s := by
  obtain ⟨tip,triple,header⟩ := a.tip r
  have mem (q : Word) (safe : 0x80000 ≤ q.toNat ∧ q.toNat < 0xb2010 ∧ q ∉ renewed) :=
    a.live.keep q safe.1 safe.2.1 safe.2.2
  funext i
  match i with
  | 0 =>
    rw [TopHash.tipWords,TopHash.tipHeader,header,tip.nonce,triple,
      mem _ (by unfold renewed; decide),mem _ (by unfold renewed; decide),mem _ (by unfold renewed; decide)]
    rfl
  | 1 => exact a.live.tree
  | 2 | 3 | 4 | 5 | 6 | 7 =>
    rw [TopHash.tipWords,triple,mem _ (by unfold renewed; decide)]
    rfl
  | _+8 => rfl
end
#print axioms Reload.tip
#print axioms Reload.words
end Alias29.U2752.HT3.Launch.Group
