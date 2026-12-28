import Uniform2752JoinPrefix
import Uniform2752JoinServed

/-! One internal producer in mode one. The execution contract separates
the fixed layout from the count, STEP, CUR and list being built. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinPackets (header)
open Uniform2752.JoinClean (scan pack)
open Uniform2752.JoinReuse (Pair)
open JoinRecover (Child)
open JoinLoop (fieldNat)
open TopSeek (loc draw other batch Span)
open TopBatch (w)
open Signer.Scan.RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

structure Job (q : Hash) where
  tree : Tree
  prep : Tree.Prepare
  index : Nat
  inner : index < leaves tree.layer
  l : Child
  r : Child
  m : Nat
  cap : Nat
  d : Nat
  k : Nat
  clean : ((packets l r m cap).map ((scan tree prep).read (JoinWrite.table q) index)).Nodup

variable {q : Hash} (z : Job q)

def Job.value := (scan z.tree z.prep).read (JoinWrite.table q) z.index
def Job.list := packets z.l z.r z.m z.cap
def Job.limit := z.l.first.length + z.r.first.length + z.cap
abbrev Job.atSeek (s : MachineState) := Prefix s z.l z.r z.m z.cap z.d z.k z.value

structure Static (z : Job q) (s : MachineState) (n : Nat) : Prop where
  span : Span (s.getReg .x4) 64
  low : 0x2060 ≤ (s.getReg .x4).toNat
  nr : TopSeek.root s = false
  node : TopSeek.tip s = false
  mode : s.getReg .x7 = 1
  stop : TopSeek.full s = true ↔ n = z.cap
  fit : fieldNat s 0+1 < 2^32
  geo : Geometry s (draw s) (other s) z.l.first.length z.r.first.length (fieldNat s 0)
  drawn : (TopSeek.first s (draw s)).toNat =
    if fieldNat s 0%2 = 0 then z.l.start else z.r.start
  otherBase : (TopSeek.first s (other s)).toNat = partner z.l z.r (fieldNat s 0)
  left : Served s z.l z.m ((fieldNat s 0+2)/2)
  right : Served s z.r z.m ((fieldNat s 0+1)/2)
  lo : Beyond s z.l.start
  hi : Beyond s z.r.start
  lower : Beyond s z.d
  aligned : z.d%8 = 0
  room : z.d+32*z.cap ≤ 2^24
  ready : n < z.cap → Ready s n z.k z.d (w (header (z.tree.producer z.index) (pack 0 0)))
    (z.tree.producer z.index).tree

def Layout (z : Job q) (s : MachineState) :=
  ∀ {t out}, Stable s t z.d z.cap → z.atSeek t out → Static z t out.length

variable {z} {s t : MachineState} {out : List Pair} {b : Word}

theorem Layout.tail (h : Layout z s) (st : Stable s t z.d z.cap) : Layout z t :=
  fun k data => h (st.trans k) data

theorem Static.row {n : Nat} (h : Static z s n) (next : Static z t n)
    (keep : TopSeek.Kept s t) (frame : t.getReg .x4 = s.getReg .x4)
    (dx : t.getReg .x9 = draw s) (py : t.getReg .x8 = other s)
    (fields : JoinRange.Fields t z.l.first.length z.r.first.length (fieldNat s 0)) :
    Row t z.l z.r z.m (fieldNat t 0) := by
  rw [kept_field keep frame]
  have first (reg : Reg) : TopSeek.startAt t reg = TopSeek.first s (t.getReg reg) := by
    simp only [TopSeek.startAt,TopSeek.first,MachineState.getMem,keep.mem]
  have left := next.left
  have right := next.right
  rw [kept_field keep frame] at left right
  exact served_row left right fields (by rw [first,dx];exact h.drawn)
    (by rw [first,py];exact h.otherBase)

def Turn (z : Job q) (b : Word) (s : MachineState) (out : List Pair) :=
  ∃ t blocks xs, Run q s t blocks ∧ Stable s t z.d z.cap ∧ z.atSeek t xs ∧
    xs.length = out.length+blocks ∧
    ((t.pc = loc b (LowerSeek.fullIndex b) ∧ xs.map (body z.l z.r) = z.list) ∨
     (t.pc = b ∧ fieldNat t 0 + xs.length = fieldNat s 0 + out.length + 1))

theorem turn (site : LowerSeek.Site b) (pc : s.pc = b) (layout : Layout z s)
    (state : z.atSeek s out) : Turn z b s out := by
  have h := layout (.refl _ _ _) state
  have parked := state.cursor
  rw [← h.otherBase] at parked
  have mode : batch s = true := by rw [batch,h.mode];rfl
  obtain ⟨t,c,path,keep,frame,res⟩ :=
    resume site pc h.span h.nr h.node state.bounds.1 h.stop parked mode h.geo
  have stable : Stable s t z.d z.cap := (of_update (of_kept keep frame) h.low h.span).1
  have moved := state.move keep frame
  rcases res with ⟨here,eq⟩ | ⟨here,room,dx,py,fields,atRow⟩
  · exact ⟨t,0,out,.steps path,stable,moved,rfl,.inl ⟨here,by rw [Job.list,packets_eq,eq]⟩⟩
  · have next := layout stable moved
    have row := h.row next keep frame dx py fields
    rw [← kept_field keep frame 0] at atRow
    obtain ⟨u,k,run,exit⟩ := row.execute q z.prep site here next.span
      (by rw [py];exact h.geo.partner) (by rw [dx];exact h.geo.draw) rfl next.fit
      atRow room z.inner (next.ready room) next.left.delivered next.right.delivered
      next.lo next.hi next.lower next.aligned next.room moved.data z.clean
    obtain ⟨xs,back,afterRow,live,len,step⟩ := progress moved exit next.mode next.low next.span
      next.lower room row.other
    rw [kept_field keep frame] at step
    have e : Run q s u k := by simpa only [Nat.zero_add] using (Run.steps path).trans run
    exact ⟨u,k,xs,e,stable.trans afterRow,live,len,.inr ⟨back,step⟩⟩

#print axioms turn
end
end Alias29.U2752.JoinPick
