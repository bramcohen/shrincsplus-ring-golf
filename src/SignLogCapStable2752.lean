import SignLogCapLiveSuffix2752

/-! See docs/reduction/SignLogCapStable2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (field draw other side)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {z : Site} {s t u : MachineState} {ps : List Word} {d : Word}
    {x y : RowLabel} {xs : List RowLabel} {b : Bool}

def rootAddr : Site → Word
  | .owner _ => 0x101040
  | .lower _ => 0x92040

def safe : Site → Word → Prop
  | .owner _, q => 0x100070 ≤ q.toNat
  | .lower _, q => 0x92000 ≤ q.toNat ∧ (q.toNat < 0xb2010 ∨ 0xb2070 ≤ q.toNat)

structure Zone (z : Site) (s : MachineState) : Prop where
  root : s.getReg .x4 = z.rootAddr
  child : z.safe (draw s)
  apart : draw s ≠ alignToDword (Scan.cur s)
  low : z.safe (source s)
  high : z.safe (source s + 8)

structure Back (z : Site) (u t : MachineState) : Prop where
  pc : t.pc = z.seek
  node : t.getReg .x4 = u.getReg .x4
  ref : t.getReg .x6 = u.getReg .x6
  pass : t.getReg .x7 = u.getReg .x7
  twins : t.getReg .x26 = u.getReg .x26
  keep : ∀ q, z.safe q → t.getMem q = u.getMem q

structure SameRow (s t : MachineState) : Prop where
  node : t.getReg .x4 = s.getReg .x4
  ref : t.getReg .x6 = s.getReg .x6
  pass : t.getReg .x7 = s.getReg .x7
  bit : TopSeek.field t 24 = TopSeek.field s 24
  child : draw t = draw s
  opposite : other t = other s
  address : source t = source s
  low : t.getMem (source s) = s.getMem (source s)
  high : t.getMem (source s + 8) = s.getMem (source s + 8)

theorem RootRow.move (a : RootRow s b y) (move : SameRow s t) : RootRow t b y := by
  have eq : Scan.cur t = Scan.cur s := congrArg (· + 28) move.node
  refine ⟨move.node.trans (a.root.trans move.ref.symm),move.pass.trans a.lazy,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [move.node]; exact a.span
  · rw [move.opposite]; exact a.partner
  · rw [move.child]; exact a.child
  · rw [move.bit]; exact a.sideEq
  · rw [move.address]; exact a.valid
  · rw [move.address,eq]; exact a.apart
  · unfold Record
    rw [move.address,move.low,move.high]
    exact a.record

theorem Zone.move (a : Zone z s) (move : SameRow s t) : Zone z t := by
  refine ⟨move.node.trans a.root,?_,?_,?_,?_⟩
  · rw [move.child]; exact a.child
  · rw [move.child,show Scan.cur t = Scan.cur s from congrArg (· + 28) move.node]
    exact a.apart
  · rw [move.address]; exact a.low
  · rw [move.address]; exact a.high

theorem Reload.same (get : Reload s t) : SameRow s t := by
  have keep (i : Nat) : TopSeek.field t i = TopSeek.field s i := by
    simp only [TopSeek.field,TopSeek.word,MachineState.getMem,get.mem,get.node]
  have child : draw t = draw s := by rw [draw,draw,keep,keep]
  refine ⟨get.node,get.regs .x6 (by decide),get.regs .x7 (by decide),keep _,child,?_,?_,
    congrFun get.mem _,congrFun get.mem _⟩
  · rw [other,other,keep,keep]
  · simp only [source,TopSeek.first,MachineState.getMem,get.mem,child,keep]

theorem Routed.same (go : Routed z s u b y x ps d xs) (back : Back z u t)
    (row : RootRow s b y) (zone : Zone z s) : SameRow s t := by
  obtain ⟨p,_,_,mem,_⟩ := go.rest
  have node := back.node.trans (go.regs .x4 (by decide))
  have fixed (q : Word) (ok : z.safe q) (ne : q ≠ alignToDword (Scan.cur s)) :
      t.getMem q = s.getMem q :=
    (back.keep q ok).trans ((congrFun mem q).trans (MachineState.getMem_setMem_ne ne))
  have left : TopSeek.field t 16 = TopSeek.field s 16 := by
    unfold TopSeek.field TopSeek.word
    rw [node,fixed]
    · rw [zone.root]
      cases z <;> simp only [rootAddr,safe] <;> decide
    · unfold Scan.cur
      rw [zone.root]
      cases z <;> simp only [rootAddr] <;> decide
  have step : TopSeek.field t 24 = TopSeek.field s 24 := by
    have current : TopSeek.field t 24 = TopSeek.field u 24 := by
      unfold TopSeek.field TopSeek.word
      rw [back.node,back.keep]
      rw [go.regs .x4 (by decide),zone.root]
      cases z <;> simp only [rootAddr,safe] <;> decide
    rw [current]
    unfold TopSeek.field
    rw [go.regs .x4 (by decide),TopSeek.word_eq_getWord32 row.span.1,
      TopSeek.word_eq_getWord32 row.span.1]
    change Append.pointer u (s.getReg .x4 + 24) = Append.pointer s (s.getReg .x4 + 24)
    have link := Append.other_link (s := s) (q := s.getReg .x4 + 24)
      (row.span.load 28 (by decide) (by decide)) (row.span.load 24 (by decide) (by decide))
      (by rw [zone.root]; cases z <;> simp only [rootAddr] <;> decide) ((p+28).truncate 32)
    unfold Append.pointer at link ⊢
    simp only [WordMem.getWord32_eq,MachineState.getMem,mem,Scan.cur] at link ⊢
    exact link
  have child : draw t = draw s := by rw [draw,draw,left,step]
  refine ⟨node,back.ref.trans (go.regs .x6 (by decide)),back.pass.trans (go.regs .x7 (by decide)),
    step,child,?_,?_,fixed _ zone.low row.apart.1,fixed _ zone.high row.apart.2⟩
  · rw [other,other,left,step]
  · rw [source,source,child,step,TopSeek.first,TopSeek.first,fixed _ zone.child zone.apart]

end Alias29.U2752.LogHeads.Bucket.Site
