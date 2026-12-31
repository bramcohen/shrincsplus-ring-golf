import SignLogCapChildInitialPoint2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (Held ExtensionMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Heap (Placed endAt)
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen decoded)
open OwnerMatched (request)

open Lazy (ScanData ScanSuffix count AtRow siteHeight Batch sameTag SavedIndex)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open Heap (rowModulus)
open TopSeek (word)

variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep_zero le_disc_emitHalfStep)
variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket (Site)
open Alias29.U2752.LogHeads.Bucket.Site (Point AtChild Pick ordinal ordinalFrames rootWindow)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (RootPair cutControl)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
open Alias29.U2752.LogCap.OwnerStart (Source Start)
open Alias29.U2752.LogCap.OwnerPass (Context)
open Attached.Route (height)
open Uniform2752.Digest (Mark)
open Uniform2752.Loop (History)
open OwnerPath (top)
variable {z tr : MachineState} {mark : Mark} {fs : History Place}
open Uniform2752.GiveUp.LogRows.Orders (TreeModel RootModel)
open Alias29.U2752.LogHeads.Bucket.Site (Insertion)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (PairMemory)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (TracePrefix)

theorem Ready.spent_zero (ready : Ready h s t) : spent h t (fun _ => 0) = 0 := by
  apply Finset.sum_eq_zero
  intro q hq
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hq
  obtain ⟨step,cur⟩ := ready.emptyCursor (by omega : 1 ≤ q) hi
  have zero : tested h t q = 0 := tested_zero (n := 0) (by rw [step]; rfl) cur
  simp [costAt,zero]

theorem firstInsert {Q V : Type} [DecidableEq Q] {tree : Nat → TreeModel Q RowLabel}
    {answers : Q → Alias29.Shortage.Ans}
    (src : Source z tr g mark fs i j p s) (start : Start z tr g mark fs i j p s t)
    (model : RowModel (height p) g t (t.getMem 4320) tree answers)
    (M : RootModel Q V 0) (good : (M.rootOf answers).Good 0)
    (left : (tree 2).evalPhys answers = (M.left.evalPhys answers).map (List.map M.toLabel))
    (right : (tree 3).evalPhys answers = (M.right.evalPhys answers).map (List.map M.toLabel))
    (choices : Signer.OwnerMenu.Choices t)
    (carry : (t.getMem 0x18f0).toNat = veto.val) (more : OwnerOffer.count t ≠ 0)
    (ctx : Context p a sa t) {first : V} {tail : List V}
    (live : M.left.evalPhys answers = some (first :: tail)) :
    let h := height p
    let l := offerTree h
    let rows := physicalLists tree answers
    ∃ u w d r, Prefix SignerLog.image g ownerStop t u r ∧
      RootHit l h g t rows (labelsOf rows) 2 u d ∧ Progress h 2 t u (fun _ => 0) d ∧
      d 2 = 0 ∧ r + 42 ≤ spent h u d + 95 ∧
      Prefix SignerLog.image g ownerStop u w 42 ∧ TracePrefix g ownerStop u w 42 [request u] ∧
      Insertion (childLayout h).occupiedSpace l p veto true 0 (M.toLabel first) w ∧
      ChildReady w ∧ CacheOK g t w ∧ Frozen t w ∧ ControlMemory t w ∧
      Held (childLayout h).occupiedSpace w (remaining h 2 - 1 + 1) (TopHash.slot u) ∧
      w.getReg .x8 = TopHash.slot u ∧ LogHeads.Append.pointer w (w.getReg .x8+28) = 0 ∧
      PairMemory u w := by
  obtain ⟨ls,rs,lft,_,bl,_,ok⟩ := model.ofRoot M good left right
  have eq := Option.some.inj (lft.symm.trans live)
  subst ls
  obtain ⟨_,_,_,run,inputs⟩ := startRunning start (physicalLists tree answers)
    (labelsOf (physicalLists tree answers))
  have point := initialPoint src start carry more ctx
  have nz : 0 < (physicalLists tree answers 2).length := by simp [bl]
  obtain ⟨u,w,d,r,path,hit,prog,same,cost,ret,trace,call,rest⟩ :=
    run.pendingRoot (j := 2) (b := true) (inputs ok choices) rfl point nz (firstHeight p)
  obtain ⟨_,_,_,_,_,ready,_⟩ := start.installed
  rw [ready.spent_zero,Nat.zero_add] at cost
  have value : (physicalLists tree answers 2)[0]'nz = M.toLabel first := by simp [bl]
  change Insertion _ _ _ _ true 0 ((physicalLists tree answers 2)[0]'nz) w at call
  rw [value] at call
  exact ⟨u,w,d,r,path,hit,prog,same,cost,ret,trace,call,rest⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
