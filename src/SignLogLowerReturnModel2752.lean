import SignLogLowerReturnLoop2752

/-! Reassemble an isolated request. Its budget includes its own lead,
builder, installation and search. Its row and path table survive to
the selected return independently of the physical caller's counters. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer lower resultPC)
open Attached.Route (row cursor depth Picked)
open Attached.Route.LowerCall (Safe Preserved)
open Alias29.U2752.LogHeap.Logical (Inputs Heap H₀ AtSeek Side)
open Alias29.U2752.LogHeap.Logical.Traverse (Caller FinishRun FinishAt Won
  initialRoom searchPrice roundRoom)
open Uniform2752.Digest (Place)
open Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {x : Paid} {s d w u v t b : MachineState} {l : Layer} {y : ℕ}
  {h : Hash} {p : Place} {I : Inputs} {tag : Option Heap} {qs rs : List Query}

theorem SeekEntry.caller (a : SeekEntry l I s t u) (shared : Shared l I t)
    (zero : s.getMem 0x18f8 = 0) :
    Caller l I u ∧ 10 + (403 + 74 * LowerFrames.length l) + roundRoom l H₀ u ≤
      Offers.blocks l + Offers.ordinary l := by
  have word : u.getMem 0xb2008 = I.tree :=
    (a.ready.mem _ (by decide) (by decide) (.inr (by cases l <;> decide))).trans shared.1
  have pad : Offers.pad u = 0 := by unfold Offers.pad; rw [a.pad,zero]; rfl
  exact ⟨⟨a.env,word,by rw [a.credit]; exact (Offers.ceilings l).1,by omega⟩,
    initialRoom (searchPrice l H₀) a.credit pad⟩

structure ModelRun (x : Paid) (l : Layer) (y : ℕ) (h : Hash) (p : Place)
    (I : Inputs) (tag : Option Heap) (qs : List Query) (t : MachineState) : Prop where
  path : ∃ j, Prefix image h (stop l) (start x.v p y l) t j ∧
    TracePrefix h (stop l) (start x.v p y l) t j qs ∧ j + 7000 ≤ CYCLE_LIMIT
  result : FinishAt h l I tag t
  index : t.getMem (Lower.rowSlot (lower l)) = HT3.word (Attached.Route.row p l)
  position : t.getMem 0x1908 = HT3.dst (cursor x.p l)
  table : PathData.Table t
  leaf : (t.getMem 0x1100).toNat < 412

theorem ModelBuild.run (model : ModelBuild x s l y h qs I p)
    (entry : Entry x d w l y u s) (physical : SeekEntry l I s t b)
    (models : ∀ a, AtSeek l I H₀ a → Caller l I a → Side l b a →
      ∃ v, FinishRun l I h H₀ a tag rs v) :
    ∃ v, ModelRun x l y h p I tag (qs ++ rs) v := by
  obtain ⟨r,z,n,call,lim,side,counts,fields,built,shared,i,path,tr,cap⟩ := model
  obtain ⟨a,j,setup,empty,price,ready⟩ := built.setupSeek shared counts
  obtain ⟨cs,room⟩ := ready.caller shared call.pad
  obtain ⟨v,run⟩ := models a ready.seek cs (side.atSeek physical ready)
  obtain ⟨k,finish,trace,cost⟩ := run.path
  have keep := ready.frame.trans run.frame
  have coords : Stores.Decoded (modelDecode x p) p := Stores.A5.synthetic x.v p
  refine ⟨v,⟨_,path.trans (setup.trans finish),tr.trans (empty.trans trace),?_⟩,
    run.result,?_,?_,?_,?_⟩
  · have bound := Retry.request_room x.p l
    have hi : reportSteps l ≤ 721000000 := by cases l <;> decide
    have maxCost : 5523 + 721000000 + 7000 ≤ CYCLE_LIMIT := by decide +kernel
    omega
  · rw [keep (Lower.rowSlot (lower l)) (by cases l <;> unfold Safe <;> decide),
      fields.low (Lower.rowSlot (lower l)) (by cases l <;> decide)]
    cases l
    · exact coords.slot
    · exact coords.column
    · exact coords.first
  · rw [keep 0x1908 (by unfold Safe; decide),← side.cursor,entry.req.cursor]
  · exact fields.table.transfer (fun q hi _ => keep q (.inr (.inr (.inr (by omega)))))
  · rw [keep 0x1100 (by unfold Safe; decide),fields.low 0x1100 (by decide),coords.row,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := p.2.2.2.isLt; omega)]
    exact p.2.2.2.isLt

theorem ModelRun.selected {G : Heap} {q : Place} {pairs : Lower.Pairs}
    (run : ModelRun x l y h p I (some G) qs t) (pick : Picked q l pairs t)
    (req : Attached.Route.row q l = Attached.Route.row p l) (pos : cursor q l = cursor x.p l) :
    Selected h x.v l y p q t pairs qs := by
  have won : Won l I G t := run.result.1
  obtain ⟨i,path,trace,cap⟩ := run.path
  have lim : Retry.allowance q l ≤ 7000 := by
    have depth : Attached.Route.depth q l ≤ 9 :=
      (Lower.depth_bound (lower l) (Attached.Route.row q l)).2
    unfold Retry.allowance
    omega
  exact ⟨⟨i,path,trace,by omega⟩,won.pc,won.one,won.base,Attached.Route.row_bound q l,
    by rw [req]; exact run.index,by rw [pos]; exact run.position,Attached.Route.room q l,
    pick.left,pick.right,pick.trail,run.table.lower _,fun _ => run.leaf,pick.digits⟩

#print axioms SeekEntry.caller
#print axioms ModelBuild.run
#print axioms ModelRun.selected
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
