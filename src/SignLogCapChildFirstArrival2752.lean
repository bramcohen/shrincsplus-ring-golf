import SignLogCapChildFirstBanks2752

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
open Alias29.U2752.LogHeads.Bucket (NewEntry group)
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site
  (head Planted OwnerData ReadyArrival Insertion Inserted Boundary Fixed raised TwoBanks)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (PairMemory MenuSame)
open OwnerPath (top)
variable {X : OwnerData} {reserve : Nat}

def FirstReturn (h : Height) (g : Hash) (entry : MachineState) (l : OwnerOffer.Tree)
    (p : Place) (veto : Fin (newCT 0)) (y : RowLabel) (X : OwnerData)
    (s : MachineState) (reserve : Nat) : Prop :=
  ∀ t, PairMemory s t → CacheOK g entry t → Frozen entry t →
    Held (childLayout h).occupiedSpace t (remaining h 2 - 1 + 1) (TopHash.slot s) →
    t.getReg .x8 = TopHash.slot s →
    Insertion (childLayout h).occupiedSpace l p veto true 0 y t → ChildReady t →
    ∀ u, Inserted (.owner l) t u (head ((childLayout h).limit 2) (bankTag 0 y)) →
    ∀ w, Boundary (.owner l) (raised ((Site.owner l).returned u)) w →
    Site.Fixed (raised ((Site.owner l).returned u)) w → ChildReady w →
    MenuSame (raised ((Site.owner l).returned u)) w →
    TwoBanks (childLayout h).occupiedSpace l p w true [y] [] → X 1 w reserve

theorem RootHit.firstArrival (hit : RootHit l h g entry lists v 2 t d)
    (inputs : Inputs h g entry lists v) (ready : Ready h u s)
    (point : Point l p veto a sa (ordinal true 0) s)
    (height : top (PathWire.owner (PathWire.profile p)) = remaining h 2 - 1 + 1)
    (path : Prefix SignerLog.image g ownerStop s t n)
    (prog : Progress h 2 s t (fun _ => 0) d) (same : d 2 = 0)
    (fresh : NewEntry (bankTag 0) (lists 2) 0 y)
    (budget : n+12374+reserve ≤ m)
    (next : FirstReturn h g entry l p veto y X t reserve) :
    ReadyArrival g l p veto a sa X 0 true y [] s m := by
  have min : 4 ≤ h.count := by cases h <;> decide
  have lo : 2 ≤ 2 := by decide
  have near : 2 < 4 := by decide
  have leftCap := (childCaps (h := h) lo near).1
  have rightCap := (childCaps (h := h) (j := 3) (by decide) (by decide)).1
  have pair := pairFromHeld lo (by omega) hit.ptr hit.run.root hit.run.ready hit.left hit.right
  have f := hit.run.frames
  have tab := f.fields.table f.placed lo (by omega) hit.ptr (by omega)
  rw [(childCaps (h := h) lo near).2,same] at tab
  have base : (TopHash.start t).toNat = (childLayout h).base 2 := by
    rw [TopHash.start,hit.ptr]
    exact f.placed.bases 2 lo (by omega)
  have root := hit.rootPair (b := true) rfl point prog
  have value : (lists 2)[d 2]'hit.live = y := by
    apply Option.some.inj
    exact (List.getElem?_eq_getElem hit.live).symm.trans (by rw [same]; exact fresh.item)
  obtain ⟨left,right⟩ := firstBanks ready prog f.placed l p
  refine (childLayout h).arrival (ys := []) hit.pc pair tab root hit.run.ready hit.run.cache
    hit.run.frozen inputs.choices lo leftCap (by decide) rightCap base same.symm height
    hit.left hit.right (hit.reply.trans value) fresh (by decide) left right
    ((childLayout h).heads_apart leftCap rightCap) (by simp) (by simp)
    path budget prog.ctrl point.ctx ?_
  intro z mem cache fr held slot call rt r ins w out fixed rw' menu banks
  rw [fresh.append] at banks
  exact next z mem cache fr held slot call rt r ins w out fixed rw' menu banks

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
