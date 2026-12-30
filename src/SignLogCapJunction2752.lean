import SignLogCapRoute2752

/-! See docs/reduction/SignLogCapJunction2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open SignerLog.Scan.OfferWire (Limbs)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {s t u : MachineState} {z : Site} {h : Hash} {ps : List Word}
  {d : Word} {x y : RowLabel} {xs : List RowLabel} {b : Bool}

def callPC (z : Site) := z.start - 24

def enter (z : Site) (s : MachineState) :=
  (s.setReg .x1 (z.callPC+4)).setPC 0x3c18

private def opcode : Site → BitVec 32
  | .lower .ht0 => 0x22c000ef
  | .lower .ht1 => 0xf58ff0ef
  | .lower .ht2 => 0xc55fe0ef
  | .owner .four => 0xbe8fc0ef
  | .owner .five => 0xc05fb0ef
  | .owner .six => 0xba0fb0ef

theorem call (h : Hash) (pc : s.pc = z.callPC) :
    Prefix image h z.cut s (z.enter s) 1 := by
  have site : CodeAt image z.callPC [z.opcode] := by
    cases z with
    | lower l => cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
    | owner l => cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have no : ¬ z.cut s := by
    cases z with
    | lower l => rintro (e|e) <;> rw [pc] at e <;> cases l <;> exact absurd e (by decide)
    | owner l => rintro (e|e) <;> rw [pc] at e <;> cases l <;> exact absurd e (by decide)
  refine step (m := .jal .x1 (0x3c18 - z.callPC)) no
    (CodeAt.fetch_at site 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)) ?_ ?_
  · cases z with
    | lower l => cases l <;> rfl
    | owner l => cases l <;> rfl
  · rw [Micro.exec,pc]
    cases z with
    | lower l => cases l <;> rfl
    | owner l => cases l <;> rfl

def ordered {α : Type} (b : Bool) (x y : α) : α × α :=
  if b then (y,x) else (x,y)

structure Loaded (z : Site) (s : MachineState) (b : Bool) (y : RowLabel)
    (ps : List Word) (d : Word) (xs : List RowLabel) : Prop where
  pc : s.pc = z.callPC
  layout : Layout (z.enter s) ps
  bucket : Contents (z.enter s) (Scan.selected (z.enter s)) ps d xs
  record : Record s (s.getReg .x20) y
  separate : Separate (Scan.cur s) (s.getReg .x20)
  side : b = true ↔ s.getReg .x14 = 0

structure Routed (z : Site) (s u : MachineState) (b : Bool) (y x : RowLabel)
    (ps : List Word) (d : Word) (xs : List RowLabel) : Prop where
  pc : u.pc = z.dest
  limbs : Limbs u (ordered b x y)
  regs : RegsPreserved [.x1,.x16,.x17,.x18,.x21,.x23] s u
  rest : ∃ p qs, ps = p::qs ∧
    u.mem = (s.setWord32 (Scan.cur s) ((p+28).truncate 32)).mem ∧
    (u.getReg .x17,u.getReg .x18) = ordered b p (s.getReg .x20) ∧
    Scan.selected u = p+28 ∧ Contents u (Scan.selected u) qs d xs

private theorem frame {a c : Word} (res : Scan.Result (z.enter s) t) :
    RegsPreserved [.x1,.x16,.x17,.x18,.x21,.x23] s (z.placed t a c) := by
  intro r hr
  have clean : r ∉ Scan.scratch := by
    cases r <;> first | exact absurd hr (by decide) | decide
  have keep := res.regs r clean
  cases r <;> first | exact absurd hr (by decide) | exact keep

theorem Loaded.route (a : Loaded z s b y ps d (x::xs)) {k : ℕ}
    (pre : Prefix image h z.cut (z.enter s) t k) (limit : k ≤ 13)
    (out : Popped (z.enter s) t ps d x xs) :
    ∃ u n, Prefix image h z.cut s u n ∧ n ≤ 19 ∧ Routed z s u b y x ps d xs := by
  obtain ⟨p,qs,rfl,addr,record,sel,tail⟩ := out.partner
  have mem := (Scan.found a.bucket.chain out.out).2.2.1
  have now : Record t (s.getReg .x20) y :=
    Record.keep (s := z.enter s) a.record a.separate mem
  have reg : t.getReg .x20 = s.getReg .x20 := out.out.regs .x20 (by decide)
  have side : t.getReg .x14 = s.getReg .x14 := out.out.regs .x14 (by decide)
  have root : t.getReg .x4 = t.getReg .x6 := by
    rw [out.out.regs .x4 (by decide),out.out.regs .x6 (by decide)]
    exact a.layout.ready.root
  have pc : t.pc = z.start := by
    rw [out.pc]
    change (z.callPC + 4 + 20) &&& ~~~1#64 = z.start
    cases z with
    | lower l => cases l <;> rfl
    | owner l => cases l <;> rfl
  have path := (call h a.pc).trans pre
  have current : Record t (t.getReg .x20) y := by rw [reg]; exact now
  cases b
  · have nz : t.getReg .x14 ≠ 0 := fun e => Bool.false_ne_true (a.side.mpr (side.symm.trans e))
    let u := z.placed t p (t.getReg .x20)
    refine ⟨u,_,path.trans (right h pc root addr nz),by omega,rfl,
      limbs (s := u) (x := x) (y := y) record current,frame out.out,p,qs,rfl,mem,?_,sel,
      ⟨tail.chain.keep rfl,tail.labels⟩⟩
    exact congrArg (fun q => (p,q)) reg
  · have eq := side.trans (a.side.mp rfl)
    let u := z.placed t (t.getReg .x20) p
    refine ⟨u,_,path.trans (left h pc root addr eq),by omega,rfl,
      limbs (s := u) (x := y) (y := x) current record,frame out.out,p,qs,rfl,mem,?_,sel,
      ⟨tail.chain.keep rfl,tail.labels⟩⟩
    exact congrArg (fun q => (q,p)) reg

end Alias29.U2752.LogHeads.Bucket.Site
