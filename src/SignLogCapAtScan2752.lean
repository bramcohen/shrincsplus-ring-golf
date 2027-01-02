import SignLogCapReload2752

namespace Alias29.U2752.LogHeads.Bucket.Site
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (Span field draw other side)
variable {z : Site} {s t : MachineState} {ps : List Word} {d q : Word}
    {x y : RowLabel} {xs : List RowLabel} {b : Bool}

def source (s : MachineState) :=
  TopSeek.first s (draw s) + ((TopSeek.field s 24 >>> (1 : Nat)) <<< (5 : Nat))

structure RootRow (s : MachineState) (b : Bool) (y : RowLabel) : Prop where
  root : s.getReg .x4 = s.getReg .x6
  lazy : s.getReg .x7 = 0
  span : Span (s.getReg .x4) 64
  partner : Span (other s) 64
  child : Span (draw s) 64
  sideEq : b = true ↔ side (TopSeek.field s 24) = 0
  valid : accessValid (source s + 24) 4 = true
  apart : Separate (Scan.cur s) (source s)
  record : Record s (source s) y

structure Live (z : Site) (s : MachineState) (b : Bool) (y : RowLabel)
    (ps : List Word) (d : Word) (xs : List RowLabel) : Prop where
  pc : s.pc = z.seek
  row : RootRow s b y
  nz : Scan.saved s ≠ 0
  data : Contents s (Scan.selected s) ps d xs
  bounds : ∀ p ∈ ps, (Scan.cur s).toNat < p.toNat ∧ p.toNat + 32 ≤ 2^32

theorem record_mem (a : Record s q x) (mem : t.mem = s.mem) : Record t q x := by
  unfold Record
  simp only [MachineState.getMem,mem]
  exact a

theorem contents_mem (a : Contents s q ps d xs) (mem : t.mem = s.mem) :
    Contents t q ps d xs := by
  refine ⟨a.chain.keep mem,?_⟩
  have rel := a.labels
  clear a
  induction rel with
  | nil => exact .nil
  | cons head _ ih => exact .cons (record_mem head mem) ih

theorem Live.load (a : Live z s b y ps d xs) (h : Hash) :
    ∃ t, Prefix image h z.cut s t 19 ∧ Reload s t ∧ Loaded z t b y ps d xs := by
  have eq : TopSeek.field s 28 = Scan.saved s := by
    unfold TopSeek.field Scan.saved Scan.cur Append.pointer
    rw [TopSeek.word_eq_getWord32 a.row.span.1]
    rfl
  obtain ⟨v,path,pc,get⟩ := reload h a.pc a.row.root a.row.span
    (by rw [eq]; exact a.nz) a.row.lazy a.row.partner a.row.child
  have cur : Scan.cur v = Scan.cur s := congrArg (· + 28) get.node
  have cur' : Scan.cur (z.enter v) = Scan.cur s := cur
  have mem : (z.enter v).mem = s.mem := get.mem
  have saved : Scan.saved (z.enter v) = Scan.saved s := by
    unfold Scan.saved Append.pointer
    rw [cur']
    simp only [WordMem.getWord32_eq,MachineState.getMem,mem]
  have nz : Scan.saved (z.enter v) ≠ 0 := fun e => a.nz (saved.symm.trans e)
  have same : Scan.selected (z.enter v) = Scan.selected s := by
    rw [Scan.selected,if_neg nz,Scan.selected,if_neg a.nz,saved]
  have root : v.getReg .x4 = v.getReg .x6 :=
    get.node.trans (a.row.root.trans (get.regs .x6 (by decide)).symm)
  have here : v.getReg .x20 = source s := get.current
  have valid : accessValid (v.getReg .x20 + 24) 4 = true := by
    rw [here]
    exact a.row.valid
  have ready : Scan.Ready (z.enter v) := by
    refine ⟨rfl,valid,root,?_,fun e => False.elim (nz e)⟩
    rw [cur']
    exact a.row.span.load 28 (by decide) (by decide)
  refine ⟨v,path,get,pc,layout_of_bounds ready ?_,?_,?_,?_,?_⟩
  · rw [cur']
    exact a.bounds
  · rw [same]
    exact contents_mem a.data mem
  · rw [here]
    exact record_mem a.row.record get.mem
  · rw [cur,here]
    exact a.row.apart
  · rw [get.bit]
    exact a.row.sideEq

theorem Live.offer (a : Live z s b y ps d (x::xs)) (h : Hash) :
    ∃ t u n, Prefix image h z.cut s u n ∧ n ≤ 38 ∧ Reload s t ∧
      Loaded z t b y ps d (x::xs) ∧ Routed z t u b y x ps d xs := by
  have clearCut : Clear z.cut := by
    cases z with
    | lower l => exact clear_lower l
    | owner l => exact clear_owner
  obtain ⟨t,path,get,loaded⟩ := a.load h
  obtain ⟨v,k,run,limit,out⟩ := pop clearCut h loaded.layout loaded.bucket
  obtain ⟨u,n,pre,bound,route⟩ := loaded.route run limit out
  exact ⟨t,u,19+n,path.trans pre,by omega,get,loaded,route⟩
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (field draw other)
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
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
variable {z : Site} {s t u : MachineState} {ps : List Word} {d : Word} {p : Place}
    {x y : RowLabel} {xs : List RowLabel} {b : Bool} {h : Hash}

structure AtScan (z : Site) (s : MachineState) (b : Bool) (y : RowLabel)
    (ps : List Word) (d : Word) (xs : List RowLabel) : Prop where
  index : s.getReg .x13 = TopSeek.field s 24
  row : RootRow s b y
  zone : Zone z s
  loaded : Loaded z s b y ps d xs
  bounds : ∀ q ∈ ps, (Scan.cur s).toNat < q.toNat ∧ q.toNat + 32 ≤ 2^32

theorem Live.scan (a : Live z s b y ps d xs) (zone : Zone z s) (h : Hash) :
    ∃ t, SignerLog.Scan.TargetStages.Issue.Prefix SignerLog.image h z.cut s t 19 ∧
      Reload s t ∧ AtScan z t b y ps d xs := by
  obtain ⟨v,path,get,load⟩ := a.load h
  refine ⟨v,path,get,get.index.trans get.same.bit.symm,a.row.move get.same,zone.move get.same,load,?_⟩
  rw [show Scan.cur v = Scan.cur s from congrArg (· + 28) get.node]
  exact a.bounds

theorem AtScan.resume (a : AtScan z s b y ps d (x::xs)) (go : Routed z s u b y x ps d xs)
    (back : Back z u t) (rest : ∃ q qs, ps = q::qs ∧ Scan.saved t = q+28 ∧
      Scan.selected t = q+28 ∧ Contents t (Scan.selected t) qs d xs) :
    Zone z t ∧ Live z t b y ps.tail d xs := by
  have move := go.same back a.row a.zone
  obtain ⟨q,qs,rfl,saved,_,tail⟩ := rest
  refine ⟨a.zone.move move,back.pc,a.row.move move,?_,tail,?_⟩
  · rw [saved]
    exact a.loaded.layout.nz q (List.mem_cons_self ..)
  · rw [show Scan.cur t = Scan.cur s from congrArg (· + 28) move.node]
    exact fun w hw => a.bounds _ (List.mem_cons_of_mem _ hw)
end

end Alias29.U2752.LogHeads.Bucket.Site
