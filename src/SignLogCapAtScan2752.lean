import SignLogCapStable2752

/-! See docs/reduction/SignLogCapResumed2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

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

end Alias29.U2752.LogHeads.Bucket.Site
