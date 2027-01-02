import SignLogCapChildRootDraw2752
import SignMenuRoute2752
import SignLogCapChildSource2752
import SignLogCapReadySteps2752
import SignLogCapChildOwnerAdvance2752
import SignLogCapChildEmptyBanks2752
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (Held)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option maxHeartbeats 1800000

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen)
open OwnerMatched (request)

open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex

variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket.Site (Point ordinal)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (RootPair)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
open Alias29.U2752.LogHeads.Bucket.Site (Insertion)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (rootExtension PairMemory OccupiedFrame)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (TracePrefix)
open OwnerPath (top)

theorem RootHit.cut (hit : RootHit l h g entry lists v j s c)
    (a : Inputs h g entry lists v) (lo : 2 ≤ j) (near : j < 4)
    (root : RootPair l p veto b (c j) s)
    (height : top (PathWire.owner (PathWire.profile p)) = remaining h j - 1 + 1) :
    ∃ t, Prefix SignerLog.image g ownerStop s t 42 ∧
      TracePrefix g ownerStop s t 42 [request s] ∧
      Insertion (childLayout h).occupiedSpace l p veto b (c j) ((lists j)[c j]'hit.live) t ∧
      ChildReady t ∧ CacheOK g entry t ∧ Frozen entry t ∧ ControlMemory s t ∧
      OccupiedFrame ((childLayout h).used c) s t ∧
      Held (childLayout h).occupiedSpace t (remaining h j - 1 + 1) (TopHash.slot s) ∧
      t.getReg .x8 = TopHash.slot s ∧ LogHeads.Append.pointer t (t.getReg .x8+28) = 0 ∧
      PairMemory s t := by
  have min : 4 ≤ h.count := by cases h <;> decide
  have hi : j < h.count := by omega
  have high : j < 2*h.count := by omega
  have room := hit.live.trans_le (a.listsOK.cap j lo high)
  have pair := pairFromHeld lo (by omega) hit.ptr hit.run.root hit.run.ready hit.left hit.right
  have frames := hit.run.frames
  have tab := frames.fields.table frames.placed lo hi hit.ptr room
  rw [(childCaps (h := h) lo near).2] at tab
  have pos : (TopHash.slot s).toNat = (childLayout h).slot j (c j) :=
    (Heap.slot_eq hit.ptr).trans (frames.placed.window lo high).endEq
  have slot : (childLayout h).occupiedSpace (TopHash.slot s) := ⟨j,c j,lo,room,pos⟩
  obtain ⟨t,path,trace,call,rest⟩ :=
    rootExtension hit.pc pair tab root hit.run.ready hit.run.cache hit.run.frozen a.choices
      ((childLayout h).used_pool c) ((childLayout h).margins lo room pos)
      ((childLayout h).pool.entry _ slot) slot (childLayout h).used_sub height hit.left hit.right
  rw [hit.reply] at call
  exact ⟨t,path,trace,call,rest⟩

theorem Running.pendingRoot (run : Running h g entry lists v (fun _ => True) s c)
    (a' : Inputs h g entry lists v) (side : j = if b then 2 else 3)
    (point : Point l p veto a sa (ordinal b (c j)) s)
    (live : c j < (lists j).length)
    (height : top (PathWire.owner (PathWire.profile p)) = remaining h j - 1 + 1) :
    ∃ u t d r, Prefix SignerLog.image g ownerStop s u r ∧
      RootHit l h g entry lists v j u d ∧ Progress h j s u c d ∧ d j = c j ∧
      spent h s c + r + 42 ≤ spent h u d + 95 ∧
      Prefix SignerLog.image g ownerStop u t 42 ∧ TracePrefix g ownerStop u t 42 [request u] ∧
      Insertion (childLayout h).occupiedSpace l p veto b (c j) (lists j)[c j] t ∧
      ChildReady t ∧ CacheOK g entry t ∧ Frozen entry t ∧ ControlMemory s t ∧
      Held (childLayout h).occupiedSpace t (remaining h j - 1 + 1) (TopHash.slot u) ∧
      t.getReg .x8 = TopHash.slot u ∧ LogHeads.Append.pointer t (t.getReg .x8+28) = 0 ∧
      PairMemory u t := by
  have lo : 2 ≤ j := by rw [side]; split <;> decide
  have near : j < 4 := by rw [side]; split <;> decide
  have min : 4 ≤ h.count := by cases h <;> decide
  have small : c j < 12250 := (live.trans_le (a'.listsOK.cap j lo (by omega))).trans_eq
    (childCaps lo near).1
  obtain ⟨z,_,path,pc,ptr,start,keep⟩ := run.rootDraw point small
  rw [← side] at ptr
  obtain ⟨u,d,r,walk,hit,moved,same,cost⟩ := start.rootHit a' lo near pc ptr live
  obtain ⟨first,free⟩ := Progress.unchanged (h := h) (c := c) keep (by omega : j < 128)
  have prog := first.trans moved
  have root := hit.rootPair side point prog
  rw [← same] at root
  obtain ⟨t,back,trace,call,ready,cache,fr,ctrl,_,tree,addr,zero,mem⟩ := hit.cut a' lo near root height
  have value : (lists j)[d j]'hit.live = (lists j)[c j] := by simp only [same]
  rw [value,same] at call
  exact ⟨u,t,d,_,path.trans walk,hit,prog,same,by omega,back,trace,call,ready,cache,fr,
    fun z hz => (ctrl z hz).trans (prog.ctrl z hz),tree,addr,zero,mem⟩
end
section
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

section
open Uniform2752.Digest (Place)
open OwnerPath (top)
open Attached.Route (height)
theorem firstHeight (p : Place) :
    top (PathWire.owner (PathWire.profile p)) = remaining (height p) 2 - 1 + 1 := by
  simp only [height,PathWire.profile,Stores.profileNumber]
  split_ifs <;> rfl

theorem routeHeight (p : Place) {j : Nat} (lo : 2 ≤ j) (hi : j < 4) :
    top (PathWire.owner (PathWire.profile p)) = remaining (height p) j - 1 + 1 := by
  rcases show j = 2 ∨ j = 3 by omega with rfl|rfl <;> exact firstHeight p
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket (Site)
open Alias29.U2752.LogHeads.Bucket.Site (Point ordinal)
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
variable {z tr : MachineState} {mark : Mark} {fs : History Place}

def offerTree : Height → OwnerOffer.Tree
  | .four => .four
  | .five => .five
  | .six => .six

theorem offerSeek (h : Height) : h.seek = (Site.owner (offerTree h)).seek := by
  cases h <;> rfl

theorem offerLink (h : Height) : h.link = (offerTree h).link := by
  cases h <;> rfl

theorem sourceControlData (src : Source z tr g mark fs i j p s)
    (start : Start z tr g mark fs i j p s t) :
    Signer.OfferZero.Table t ∧ SignerLog.Scan.OfferWire.FieldsAt t p := by
  obtain ⟨_,_,_,_,_,_,_,ring,tab⟩ := src
  have table : Signer.HalfDecode.Table s := tab.1
  have f := SignerLog.Scan.OfferWire.fields ring.coords ring.fields
  have r := start.search.ready
  refine ⟨table.preserve ?_,?_,?_⟩
  · intro q cell
    have := cell.bounds
    exact start.search.storage q (.inl (.inl (.inl (by omega))))
  · rw [r.fields 4320 (by decide) (by decide),f.pos]
  · intro k
    exact (r.fields _ (by fin_cases k <;> decide) (by fin_cases k <;> decide)).trans (f.digitAt k)

theorem initialPoint (src : Source z tr g mark fs i j p s)
    (start : Start z tr g mark fs i j p s t)
    (carry : (t.getMem 0x18f0).toNat = veto.val) (more : OwnerOffer.count t ≠ 0)
    (ctx : Context p a sa t) :
    Point (offerTree (height p)) p veto a sa (ordinal true 0) t := by
  obtain ⟨tab,fields⟩ := sourceControlData src start
  obtain ⟨_,_,_,_,_,ready,_⟩ := start.installed
  obtain ⟨step,cur⟩ := ready.emptyCursor (i := 1) (by decide) (by cases height p <;> decide)
  have r := start.search.ready
  have ptr : t.getReg .x4 = framePtr 1 := ready.seek.node
  refine ⟨ready.seek.pc.trans (offerSeek _),ptr.trans ready.seek.root.symm,ready.seek.pass,?_,?_,
    ⟨ready.seek.node,ready.seek.ctrl,r.state,r.link.trans (offerLink _),tab,fields,carry,more,
      ready.seek.twin⟩,ctx⟩
  · rw [TopSeek.field,ptr,step]
    rfl
  · rw [TopSeek.field,ptr,cur]
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket.Site (ordinal)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
open OwnerPath (top)
variable {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}
    {xs ys : List RowLabel} {r : Nat} {q : Word}
open Alias29.U2752.LogHeads.Bucket (NewEntry)
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site
  (OwnerData ReadyArrival Insertion Inserted Boundary raised LinkCell)
variable {X : OwnerData} {reserve : Nat}

open Alias29.U2752.LogHeads.Bucket.Site (ReadySteps)

theorem ownerSteps
    (height : top (PathWire.owner (PathWire.profile p)) = remaining h 2 - 1 + 1) :
    ReadySteps g l p veto a sa (OwnerState h g l p lists v) (lists 2) (lists 3) := by
  constructor
  · intro n bound _ y fresh s m point state
    obtain ⟨entry,c,run,inputs,left,right,banks,budget⟩ := state
    have le : c 2 = n := by omega
    have re : c 3 = n := by omega
    have small : n < 12250 := bound
    have item : NewEntry (bankTag 0) (lists 2) (c 2) y := by rw [le]; exact fresh
    have ord : ordinal true (c 2) = 2*n := by rw [le]; simp [ordinal]
    have out := ownerAdvance run inputs (j := 2) (r := 3) (b := true) rfl rfl height
      (veto := veto) (a := a) (sa := sa) (by rw [ord]; exact point) banks
      (by rw [ord]; exact left) (by rw [ord]; exact right) item (by omega)
      (m := m) (by rw [ord]; exact budget)
    rw [ord,re] at out
    exact out
  · intro n bound _ y fresh s m point state
    obtain ⟨entry,c,run,inputs,left,right,banks,budget⟩ := state
    have le : c 2 = n+1 := by omega
    have re : c 3 = n := by omega
    have small : n < 12250 := bound
    have item : NewEntry (bankTag 0) (lists 3) (c 3) y := by rw [re]; exact fresh
    have ord : ordinal false (c 3) = 2*n+1 := by rw [re]; rfl
    have out := ownerAdvance run inputs (j := 3) (r := 2) (b := false) rfl rfl height
      (veto := veto) (a := a) (sa := sa) (by rw [ord]; exact point) banks.swap
      (by rw [ord]; exact left) (by rw [ord]; exact right) item (by omega)
      (m := m) (by rw [ord]; exact budget)
    rw [ord,le] at out
    exact out
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket (Site)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (SlotBanks BankSlots)
variable {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}
    {xs ys : List RowLabel} {r : Nat} {q : Word}
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site
  (OwnerData ReadyArrival Insertion Inserted Boundary raised LinkCell)
variable {X : OwnerData} {reserve : Nat}

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial)

theorem Ready.initialSlots (ready : Ready h s t) (l : OwnerOffer.Tree) (p : Place) :
    SlotBanks (childLayout h) l p t true 2 3 0 0 [] [] := by
  obtain ⟨w,clear⟩ := ready.clearBanks
  have lc := (childCaps (h := h) (j := 2) (by decide) (by decide)).1
  have rc := (childCaps (h := h) (j := 3) (by decide) (by decide)).1
  refine ⟨_,_,_,_,⟨?_,BankSlots.empty _ _⟩,⟨?_,BankSlots.empty _ _⟩,
    (childLayout h).heads_apart lc rc⟩
  · exact (childLayout h).planted (by decide) lc
      (firstRootLimit ready.placed (i := 2) (by decide) (by decide))
      (headZero (by decide) lc fun j hj => clear.zero j hj _ (.inl rfl))
  · exact (childLayout h).planted (by decide) rc
      (firstRootLimit ready.placed (i := 3) (by decide) (by decide))
      (headZero (by decide) rc fun j hj => clear.zero j hj _ (.inr rfl))

theorem Ready.initialState (ready : Ready h s t)
    (run : Running h g t lists v (fun _ => True) t (fun _ => 0))
    (inputs : Inputs h g t lists v) (l : OwnerOffer.Tree) (p : Place) :
    OwnerState h g l p lists v 0 t (initial h.value.toNat).phi := by
  refine ⟨_,_,run,inputs,rfl,rfl,ready.initialSlots l p,?_⟩
  exact Nat.sub_le _ _

theorem initialRoom (h : Height) (small : n ≤ 3519) :
    n + (initial h.value.toNat).phi ≤ 700000000 := by
  have room := Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.room
  cases h
  · change n + (initial 4).phi ≤ _
    omega
  · change n + (initial 5).phi ≤ _
    omega
  · change n + (initial 6).phi ≤ _
    omega
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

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
variable {z tr : MachineState} {mark : Mark} {fs : History Place}
open Uniform2752.GiveUp.LogRows.Orders (TreeModel RootModel)
open Alias29.U2752.LogHeads.Bucket.Site (physical_owner_ready selectedAt)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial)
open Alias29.U2752.LogCap.OwnerPass (Handle Prepared pad)
open Alias29.U2752.SignerLog.Scan.OfferWire (answer)

theorem startPad (start : Start z tr g mark fs i j p s t) : pad t = 0 := by
  obtain ⟨_,_,out⟩ := start.search.tree
  obtain ⟨_,ready,_,_,_,zero,_⟩ := out.tree
  unfold pad
  rw [ready.frame 0x18f8 (by unfold OutsideTree; decide) (by unfold Beyond; decide),zero]
  rfl

theorem sourcePrepared {origin : MachineState} {Q V : Type} [DecidableEq Q] {tree : Nat → TreeModel Q RowLabel}
    {answers : Q → Alias29.Shortage.Ans}
    (src : Source z tr g mark fs i j p s) (start : Start z tr g mark fs i j p s t)
    (model : RowModel (height p) g t (t.getMem 4320) tree answers)
    (M : RootModel Q V 0) (good : (M.rootOf answers).Good 0)
    (left : (tree 2).evalPhys answers = (M.left.evalPhys answers).map (List.map M.toLabel))
    (right : (tree 3).evalPhys answers = (M.right.evalPhys answers).map (List.map M.toLabel))
    (choices : Signer.OwnerMenu.Choices t)
    (carry : (t.getMem 0x18f0).toNat = veto.val) (ctx : Context p a sa t)
    (credit : 1150000 ≤ LogCap.OwnerPass.slots t) (ok : ¬ M.ovfOf answers)
    (callback : Handle g (offerTree (height p)) (selectedAt g p a sa))
    (pre : Prefix SignerLog.image g ownerStop origin t n) (cost : n ≤ 3519) :
    Prepared g veto (Alias29.U2752.SignerLog.Scan.OfferWire.answer g p 0) ((M.rootOf answers).order 0) origin := by
  have more : OwnerOffer.count t ≠ 0 := by
    intro eq
    unfold LogCap.OwnerPass.slots at credit
    rw [eq] at credit
    exact absurd credit (by decide)
  refine physical_owner_ready (b := (initial (height p).value.toNat).phi) M answers good ok
    ?_ callback pre (startPad start) credit (initialRoom _ cost)
  obtain ⟨rows,vals,run,inputs,bl,br⟩ := startModel start model M good left right choices
  obtain ⟨_,_,_,_,_,ready,_⟩ := start.installed
  intro ls rs lft rgt _ _
  refine ⟨OwnerState (height p) g (offerTree (height p)) p rows vals,?_,
    initialPoint src start carry more ctx,ready.initialState run inputs _ _⟩
  rw [← bl ls lft,← br rs rgt]
  exact ownerSteps (firstHeight p)
end
end
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
