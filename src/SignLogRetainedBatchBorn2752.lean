import SignLogRetainedWalk2752
import HT3LoopTree2752

noncomputable section
namespace Alias29.U2752.SignerLog.HT3Walk
open scoped Classical
set_option autoImplicit false

open Alias29.U2752.HT3
open Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read Valid w small)
open TopCombine (loc)
open TopHash (start slot)
open Uniform2752.JoinLabel
open Signer.Scan.Attached.Route.LowerCall.Batch (mem_of_halves)
variable {im : Image} {b : Word} {s t u v : MachineState} {g : HT3.Loop.Layout}
variable {p m n i j k : Nat} {xs ys : Items} {c : ExecCost} {a : BitVec 256} {hash : Hash}

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

structure SlotEq (s t : MachineState) (x : Word) : Prop where
  lo : t.getMem x = s.getMem x
  hi : t.getMem (x+8) = s.getMem (x+8)
  links : t.getMem (x+16) = s.getMem (x+16)
  tag : extractWord32 (t.getMem (x+24)) 0 = extractWord32 (s.getMem (x+24)) 0

theorem SlotEq.trans {x : Word} (ab : SlotEq s t x) (bc : SlotEq t u x) : SlotEq s u x :=
  ⟨bc.lo.trans ab.lo,bc.hi.trans ab.hi,bc.links.trans ab.links,bc.tag.trans ab.tag⟩

theorem SlotEq.record (eq : SlotEq t u (slot s)) (rec : Matched.Record s t a m) :
    Matched.Record s u a m :=
  ⟨eq.lo.trans rec.lo,eq.hi.trans rec.hi,by rw [eq.links,rec.left],
    by rw [eq.links,rec.right],by rw [eq.tag,rec.label]⟩

theorem lowTwin (exit : TopTwins.Exit u v n b) (x : Word) (ne : x ≠ u.getReg .x4) :
    extractWord32 (v.getMem x) 0 = extractWord32 (u.getMem x) 0 := by
  obtain ⟨z,out,_,keep⟩ := exit.scan
  rw [keep _ ne]
  rcases out with ⟨_,_,same⟩ | ⟨r,_,_,_,_,mark⟩
  · rw [same]
  rw [mark]
  split
  · rename_i e
    rw [e]
    exact (TopTwins.flag_halves _).1
  split
  · rename_i e
    rw [e]
    exact (TopTwins.flag_halves _).1
  rfl

theorem oldTag (h : Matched.Table s n m) (out : Matched.Appended b s t a n m)
    (apart : (slot s).toNat+32 ≤ (TopCombine.used s).toNat) (lt : k < n) :
    extractWord32 (t.getMem (Matched.old s k+24)) 0 =
      extractWord32 (s.getMem (Matched.old s k+24)) 0 := by
  obtain ⟨u,ins,_,saved⟩ := out.prior
  have count := h.count
  have hi := h.space.dest.hi
  have before := h.before
  have lo := h.space.nodeFrame.lo
  have small : MEMORY_BYTES < 2^64 := by decide
  have atOld := h.old lt
  have off : (24 : Word).toNat = 24 := rfl
  let q := Matched.old s k+24
  have addr : q.toNat = (start s).toNat+32*k+24 := by
    unfold q
    rw [BitVec.toNat_add_of_lt (by omega),atOld,off]
  have field : q ≠ alignToDword (u.getReg .x4+52) := by
    intro eq
    rw [eq,alignToDword_toNat,ins.regs .x4 (by decide),
      BitVec.toNat_add_of_lt (by change (s.getReg .x4).toNat + 52 < 2^64; omega),
      show (52 : Word).toNat = 52 from rfl] at addr
    omega
  have arr : q ≠ alignToDword (TopCombine.used u) := by
    intro eq
    rw [eq,alignToDword_toNat,(ins.cursors h).1] at addr
    omega
  have same : t.getMem q = (TopCombine.inserted u (slot s)).getMem q := congrFun saved.mem q
  rw [TopCombine.inserted,WordMem.setWord32_eq,MachineState.getMem_setMem_ne field,
    WordMem.setWord32_eq,MachineState.getMem_setMem_ne arr] at same
  obtain ⟨v,f,done⟩ := ins.scan
  obtain ⟨r,data,pos,e⟩ := f.saved
  have ne : q ≠ v.getReg .x4 := by
    rw [f.frame]
    exact ne_of_apply_ne BitVec.toNat (by omega)
  change extractWord32 (t.getMem q) 0 = extractWord32 (s.getMem q) 0
  rw [same,lowTwin done q ne,e.mem _ (by rw [pos]; omega),data.mem _ (.inr (by omega))]

theorem slotBefore (live : Live g p m n s xs i j) (h : Bounds g p m) :
    (slot s).toNat+32 ≤ (TopCombine.used s).toNat := by
  obtain ⟨_,pos,sep⟩ := live.table h
  have := g.array.2
  have := live.cur.valid.2
  rw [pos,live.cur.ready.position,small (by omega),small (by omega)]
  unfold TopBatch.Next.Layout.pos
  omega

theorem oldSlot (live : Live g p m n s xs i j) (h : Bounds g p m)
    (out : Matched.Appended b s t a n m) (lt : k < n) :
    SlotEq s t (w (g.a+32*k)) := by
  have prior := (appendedWords live h out).1 k lt
  have lo := prior 0 (by decide)
  rw [BitVec.add_zero] at lo
  refine ⟨lo,prior 8 (by decide),prior 16 (by decide),?_⟩
  have first : start s = w g.a := by
    have := g.frame.2.2
    have := g.children.2
    have := g.slots.2
    have := g.array.2
    rw [startRead s _ h.aligned.1 (by omega) live.cur.ready.ctl.frame,
      live.cur.ready.data.start]
  have addr : w (g.a+32*k) = Matched.old s k := by
    rw [Matched.old,first,bv_ofNat_add]
  rw [addr]
  exact oldTag (live.table h).1 out (slotBefore live h) lt

theorem exactHistory (tr : FixedBatch.Exact hash im b g p m n s xs t ys c) :
    History im b g p m n s xs t ys c := by
  induction tr with
  | finish pc ready fields run done => exact .finish pc ready fields run done
  | turn pc live run action _ ih => exact .turn pc live run action ih
  | insert pc live pair call a _ _ _ reply saved cost _ ih =>
    exact .insert pc live pair call a reply saved cost ih

theorem sameSlotWords (h : Bounds g p m) (lt : k < g.r+g.cap)
    (keep : ∀ x : Word, g.a ≤ x.toNat → x.toNat%8 = 0 → x.toNat+8 ≤ g.d →
      t.getMem x = s.getMem x) : SlotEq s t (w (g.a+32*k)) := by
  have := h.space
  have := h.aligned.2
  have := g.array.2
  have pos : (w (g.a+32*k)).toNat = g.a+32*k := small (by omega)
  have atWord (d : Word) (al : d.toNat%8 = 0) (le : d.toNat ≤ 24) :
      t.getMem (w (g.a+32*k)+d) = s.getMem (w (g.a+32*k)+d) := by
    apply keep <;> rw [BitVec.toNat_add_of_lt (by omega),pos] <;> omega
  exact ⟨keep _ (by omega) (by omega) (by omega),atWord 8 (by decide) (by decide),
    atWord 16 (by decide) (by decide),by rw [atWord 24 (by decide) (by decide)]⟩

theorem priorHistory (tr : FixedBatch.Exact hash im b g p m n s xs t ys c)
    (code : Matched.Blocks im b) (h : Bounds g p m) (lt : k < n) (bound : k < g.r+g.cap) :
    SlotEq s t (w (g.a+32*k)) := by
  have := g.frame.2.2
  have := g.children.2
  have := g.array.2
  induction tr with
  | finish _ _ _ _ done =>
    apply sameSlotWords h bound
    intro x low _ hi
    exact done.mem _ (by omega) (.inl hi)
  | turn pc live run act rest ih =>
    obtain ⟨_,_,turn⟩ := turn_replay code pc live run act (exactHistory rest)
    refine SlotEq.trans ?_ (ih lt)
    apply sameSlotWords h bound
    intro x low al hi
    refine mem_of_halves ⟨al,by omega⟩ ?_ ?_
    all_goals exact turn.frame _ ⟨by omega,by omega⟩ (by omega) (by omega)
  | insert _ live _ _ _ _ _ _ _ saved _ _ ih =>
    exact (oldSlot live h saved lt).trans (ih (by omega))

theorem priorBatch (code : Matched.Blocks im b) (pc : s.pc = loc b 300)
    (input : HT3.Loop.Input g p m s) (actual : FixedBatch.Actual hash im b g p m s t ys c)
    (lt : k < g.r) : SlotEq s t (w (g.a+32*k)) := by
  obtain ⟨u,_,st,tr,_⟩ := actual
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
  refine SlotEq.trans ?_ (priorHistory tr code input.toBounds lt (by omega))
  apply sameSlotWords input.toBounds (by omega)
  intro x low _ _
  exact (congrFun mem _).trans (TopBatch.mem_other _ _ (n := g.f+44) ⟨by omega,by omega⟩ _ (by omega))

structure IssuedAt (hash : Hash) (g : HT3.Loop.Layout) (m k : Nat)
    (v t : MachineState) : Prop where
  site : slot v = w (g.a+32*k)
  frame : v.getReg .x4 = w g.f
  ready : TopHash.PairReady v
  modulus : TopHash.modulus v = divisor m
  same : SameLabels v
  kept : Keep g v t
  tree : t.getMem 0x2008 = v.getMem 0x2008
  record : Matched.Record v t (hash (TopHash.packet (TopHash.pairWords v))) m

theorem freshHistory (tr : FixedBatch.Exact hash im b g p m n s xs t ys c)
    (code : Matched.Blocks im b) (h : Bounds g p m) (lo : n ≤ k) (lt : k < n+c.blocks) :
    ∃ v, IssuedAt hash g m k v t := by
  induction tr with
  | finish _ _ _ _ _ =>
    simp only [Nat.add_zero] at lt
    omega
  | turn _ _ _ _ _ ih =>
    simp only [ExecCost.add,Nat.zero_add] at lt
    exact ih lo lt
  | @insert n i j z s u t xs ys c pc live pair call a actual tags kept reply saved cost rest ih =>
    simp only [ExecCost.add,Nat.zero_add] at lt
    rcases lo.eq_or_lt with eq|greater
    · subst k
      obtain ⟨table,pos,_⟩ := live.table h
      have full := History.insert pc live pair call a reply saved cost (exactHistory rest)
      refine ⟨s,pos,live.cur.ready.ctl.frame,pair,table.modEq,tags,kept,full.tree code h,?_⟩
      have same : SlotEq u t (slot s) := by
        rw [pos]
        have := live.cur.room
        have := live.limit
        exact priorHistory rest code h (by omega) (by omega)
      rw [← actual]
      exact same.record (saved.fields table (slotBefore live h)).1
    · exact ih (by omega) (by omega)

theorem freshBatch (code : Matched.Blocks im b) (input : HT3.Loop.Input g p m s)
    (actual : FixedBatch.Actual hash im b g p m s t ys c)
    (lo : g.r ≤ k) (lt : k < g.r+c.blocks) : ∃ v, IssuedAt hash g m k v t := by
  obtain ⟨u,d,_,tr,rfl⟩ := actual
  simp only [ExecCost.add,Nat.zero_add] at lt
  exact freshHistory tr code input.toBounds lo lt

end Alias29.U2752.SignerLog.HT3Walk
end
