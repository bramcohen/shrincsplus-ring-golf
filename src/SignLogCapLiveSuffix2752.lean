import SignLogCapReload2752

/-! See docs/reduction/SignLogCapLiveSuffix2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (Span field draw other side)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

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

end Alias29.U2752.LogHeads.Bucket.Site
