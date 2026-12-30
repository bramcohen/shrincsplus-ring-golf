import SignLogCapChildCutFrame2752
import SignLogCapChildParent2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Root cut and continuation". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Entry Tree)
open Signer.Scan.OwnerPath (top)
open Signer.Scan.PathWire (profile)
open Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair (InstalledParent atInsert)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix ownerStop)
open OwnerMatched (request)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

variable {s t entry : MachineState} {l : Tree} {p : Place} {c : Fin (newCT 0)}
  {j i : Nat} {b : Bool} {h : Hash} {P Q : Word → Prop}

structure RootPair (l : Tree) (p : Place) (c : Fin (newCT 0)) (b : Bool)
    (j : Nat) (s : MachineState) : Prop where
  installed : InstalledParent s (if b then 2 else 3)
  mode : s.getReg .x7 = 0
  left : TopSeek.word s 0x101040 16 = 0x101080
  index : (TopSeek.word s 0x101040 24).toNat = ordinal b j
  clear : TopSeek.word s 0x101040 28 = 0
  ctrl : AtChild l p c s

theorem RootPair.node (a : RootPair l p c b j s) :
    s.getReg .x4 = (Site.owner l).childFrame b := by
  rw [a.installed.node]
  cases b <;> rfl

theorem rootExtension (pc : s.pc = TopSeek.loc l.seek 90)
    (pair : TopHash.PairReady s) (table : HT3.Matched.Table s j 128)
    (root : RootPair l p c b j s) (ready : ChildReady s)
    (cache : CacheOK h entry s) (fr : Frozen entry s) (choices : Signer.OwnerMenu.Choices entry)
    (pool : Pool P) (apart : ∀ x, P x → x.toNat+32 ≤ (TopHash.slot s).toNat ∨
      (TopHash.slot s).toNat+32 ≤ x.toNat)
    (valid : Entry (TopHash.slot s)) (slot : Q (TopHash.slot s)) (inc : ∀ z, P z → Q z)
    (height : top (Signer.Scan.PathWire.owner (profile p)) = i+1)
    (left : Held P s i (s.getReg .x17)) (right : Held P s i (s.getReg .x18)) :
    ∃ t, Prefix SignerLog.image h ownerStop s t 42 ∧
      TracePrefix h ownerStop s t 42 [request s] ∧
      Insertion Q l p c b j (decoded (h (request s))) t ∧
      ChildReady t ∧ CacheOK h entry t ∧ Frozen entry t ∧ ControlMemory s t ∧
      OccupiedFrame P s t ∧ Held Q t (i+1) (TopHash.slot s) ∧
      t.getReg .x8 = TopHash.slot s ∧ Append.pointer t (t.getReg .x8+28) = 0 ∧ PairMemory s t := by
  obtain ⟨t,run,trace,ins,key,fresh,receipt⟩ := atInsert h pc pair table
  have same : PairMemory s t := pairMemory fresh rfl valid
  have ft := same.frozen fr
  have ct := same.silent.cache cache
  have keep : OccupiedFrame P s t :=
    same.occupied (fun x hx => ⟨pool.entry x hx,apart x hx⟩)
  have move {x : Word} (held : Held P s i x) : Held Q t i x :=
    Held.widen (P := P) (keep.move held.1 held.2.1 held.2.2 ct ft (choices.move ft)) inc
  have tree : Held Q t (i+1) (TopHash.slot s) :=
    pairTree fresh rfl valid slot (move left) (move right)
  obtain ⟨address,reg,frame,mode⟩ := cutReg fresh
  obtain ⟨tag,tail⟩ := cutTag fresh valid
  obtain ⟨lf,ix,cl⟩ := cutRoot same
  have near := root.installed.near (by cases b <;> decide)
  have x6 := cutKept fresh .x6 (by decide)
  have ctrl := cutControl root.ctrl same.controls (cutKept fresh .x3 (by decide))
    (cutKept fresh .x2 (by decide)) (cutKept fresh .x26 (by decide))
  refine ⟨t,run,trace,?_,cutReady fresh receipt same ready,ct,ft,same.controls,keep,tree,
    address,(by rw [address]; exact tail),same⟩
  refine ⟨ins,frame.trans root.node,(cutParent same root.node frame).trans (near.trans x6.symm),
    x6.trans root.installed.root,mode.trans root.mode,lf.trans root.left,
    by rw [ix]; exact root.index,cl.trans root.clear,ctrl,
    address.trans (cutAddress same table root.node),cutKey table key,reg,?_,?_,?_,?_⟩
  · rw [address]; exact pairRecord fresh rfl
  · rw [address]; exact tag
  · rw [height,address]; exact tree.1
  · rw [height,address]; exact tree.2.1

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
