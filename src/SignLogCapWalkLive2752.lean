import SignLogCapWalkUsage2752
import SignLogCapWalkEntry2752
import SignLogCapWalkSlots2752
import SignLogCapWalkBank2752
import SignLogCapWalkDescent2752
import SignLogCapFreshDraw2752
import SignLogCapLowerSuffix2752
import SignOwnerHitEntry
import SignLogCapChildAtRow2752
import SignLogCapWalkReentry2752

/-! The live invariant of the owner walk. See
docs/reduction/Carbon3OwnerWalkLive.md, section 1.3 (definitions) and
section 2.1 (the budget hook).

A live state is a ghost account `a`, a cut `x`, and the machine
state `u`, such that
* `Physical`: the store holds the account, both root-child head banks
  list its rows 2 and 3, the menu cache and frozen words are intact
  against `entryAt t₀ u` (the start state with the current refusal
  counter, which the offer callback advances), and the depth word of
  the start state is the height;
* `Retained`: the retry record, link, header, decode row, ring path,
  offer table, saved position, PAD below 14;
* the registers of a tree cut (`TreeRegs`) or of the offer cut
  (`OfferRegs`);
* `At`: the machine facts of the cut itself (control words, the stack
  of waiting joins, the rows at rest);
* `OK`: the Budget covers `phi` of the usage with the cut's reserve.

`Cut` is plain data. `phase` and `depth` feed the reserve table.

Hypotheses: none. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout remaining)
open Signer.Scan.Stores.OwnerOffer (count)
open Signer.Scan.Attached.Route (height)
open LogHeads.Bucket.Site (ChildReady)
open LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen entryAt)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open OwnerStart (Retry Returned Source Start)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-- The offer tree of the place. -/
def ownerTree (p : Place) : Signer.Scan.Stores.OwnerOffer.Tree :=
  Signer.Scan.OwnerFinish.tree (Signer.Scan.PathWire.owner (Signer.Scan.PathWire.profile p))

theorem ownerTree_eq (p : Place) : ownerTree p = Heap.Seek.treeOf (height p) := by
  unfold ownerTree Signer.Scan.PathWire.owner Signer.Scan.PathWire.profile height
  simp only [Signer.Scan.Stores.profileNumber]
  by_cases a : p.2.1.val < 960 <;> by_cases b : p.2.2.2.val < 312 <;> simp [a, b] <;> rfl

theorem ownerTree_seek (p : Place) : (ownerTree p).seek = (height p).seek := by
  rw [ownerTree_eq]; exact Heap.Seek.tree_seek _

theorem ownerTree_link (p : Place) : (ownerTree p).link = (height p).link := by
  rw [ownerTree_eq]; exact Heap.Seek.tree_link _

/-- The depth of the two offer inputs. -/
def ownerTop (p : Place) : Nat :=
  Signer.Scan.OwnerPath.top (Signer.Scan.PathWire.owner (Signer.Scan.PathWire.profile p))

/-- Slots of row `r` already occupied. -/
def RowUsed (h : Height) (c : Nat → Nat) (r : Nat) (x : Word) : Prop :=
  ∃ m, m < c r ∧ m < (childLayout h).cap r ∧ x.toNat = (childLayout h).slot r m

/-- A cut of the walk, as data. `depth` counts the waiting joins. -/
inductive Cut where
  | rootFresh (step : Nat)
  | rootPending (step : Nat) (xs : List Word) (e : Word)
  | atOffer (step : Nat) (xs : List Word) (e : Word)
  | back (r depth step : Nat)
  | seek (r depth : Nat)
  | tip (r depth : Nat)
  | down (r depth step : Nat)
  | scan (r depth step off : Nat) (cur : Word)
  | pair (r depth step off : Nat)

def Cut.phase : Cut → Phase
  | .rootFresh .. => .rootFresh
  | .rootPending .. => .rootPending
  | .atOffer .. => .atOffer
  | .back 1 .. => .rootBack
  | .back .. => .back
  | .seek .. => .seek
  | .tip .. => .tip
  | .down .. => .down
  | .scan .. => .scan
  | .pair .. => .pair

/-- The active depth `m` of the reserve table. -/
def Cut.depth : Cut → Nat
  | .back _ d _ => d
  | .seek _ d => d+1
  | .tip _ d => d+1
  | .down _ d _ => d+1
  | .scan _ d _ _ _ => d+1
  | .pair _ d _ _ => d+1
  | _ => 0

def Cut.isOffer : Cut → Bool
  | .atOffer .. => true
  | _ => false

structure TreeRegs (u : MachineState) : Prop where
  ready : ChildReady u
  ctrl : u.getReg .x3 = 0x100000
  root : u.getReg .x6 = 0x101040
  mode : u.getReg .x7 = 0

structure OfferRegs (t₀ u : MachineState) : Prop where
  stack : u.getReg .x2 = 0x18d0
  ctrl : u.getReg .x3 = 0x100000
  node : u.getReg .x4 = 0x101040
  root : u.getReg .x6 = 0x101040
  mode : u.getReg .x7 = 0
  radix : u.getReg .x27 = 131
  posSave : u.getMem 0x100008 = t₀.getMem 4320

structure Retained (z tree : MachineState) (h : Hash) (mark : Mark) (fs : History Place)
    (i j : Nat) (p : Place) (t₀ u : MachineState) : Prop where
  retry : Retry z tree h mark fs i j p u
  link : u.getMem 0x100000 = (ownerTree p).link
  header : Signer.Scan.PathWire.Header u
  row : ∃ n, u.getMem 4368 = Signer.Scan.HT3.word n
  path : u.getMem 0x1908 =
    Signer.Scan.HT3.dst (Signer.Scan.PathWire.ownerStart (Signer.Scan.PathWire.profile p))
  offers : Signer.OfferZero.Table u
  pos : u.getMem 4320 = t₀.getMem 4320
  padLt : pad u < 14

structure Physical (h : Height) (q : Hash) (t₀ : MachineState) (a : Account)
    (u : MachineState) : Prop where
  valid : Account.Valid h a
  store : Store h u a.c
  heads2 : ∃ ps ends, Heads u (LogHeads.Bucket.Site.head ((childLayout h).limit 2))
    (RowUsed h a.c 2) ps ends
  heads3 : ∃ ps ends, Heads u (LogHeads.Bucket.Site.head ((childLayout h).limit 3))
    (RowUsed h a.c 3) ps ends
  cache : CacheOK q (entryAt t₀ u) u
  frozen : Frozen (entryAt t₀ u) u
  depth : t₀.getMem 4376 = h.value

/-- The machine facts of one cut. -/
def At (h : Height) (l : Signer.Scan.Stores.OwnerOffer.Tree) (top : Nat) (a : Account)
    (u : MachineState) : Cut → Prop
  | .rootFresh step => AllRows h a u ∧ u.pc = l.seek ∧
      LogHeads.FreshDraw.RootFresh u 0x101040 step ∧ Lengths a 1 step 0
  | .rootPending step xs e => AllRows h a u ∧ u.pc = l.seek ∧ u.getReg .x4 = 0x101040 ∧
      LogHeads.FreshDraw.RootState u 0x101040 step ∧ Lengths a 1 step 1 ∧
      LogHeads.Scan.Held u (RowUsed h a.c (peer 1 step)) xs e
  | .atOffer step xs e => AllRows h a u ∧ u.pc = l.base ∧
      LogHeads.FreshDraw.RootState u 0x101040 step ∧ Lengths a 1 step 1 ∧
      LogHeads.Scan.Held u (RowUsed h a.c (peer 1 step)) xs e ∧
      AtDepth (childLayout h) a.c (remaining h) top (u.getReg .x17) ∧
      AtDepth (childLayout h) a.c (remaining h) top (u.getReg .x18)
  | .back r depth step => Stack h a u r depth ∧ Others h a u r ∧
      u.pc = TopSeek.loc l.seek 18 ∧ u.getReg .x4 = framePtr (supplier r step) ∧
      1 ≤ r ∧ r < h.count ∧ Control u r step 0 ∧ Lengths a r step 1 ∧
      (2 ≤ r → a.swept r = tested step 0 ∧ a.c r < (childLayout h).cap r) ∧
      (r = 1 → ∃ b : Fin 128, LogHeads.Append.pointer u
        (BitVec.ofNat 64 ((childLayout h).slot (supplier 1 step) (step/2)) + 24) =
          BitVec.ofNat 64 b.val)
  | .seek r depth => Stack h a u r (depth+1) ∧ AllRows h a u ∧ u.pc = l.seek ∧
      u.getReg .x4 = framePtr r
  | .tip r depth => Stack h a u r (depth+1) ∧ AllRows h a u ∧
      u.pc = TopSeek.loc l.seek 65 ∧ u.getReg .x4 = framePtr r ∧
      h.count ≤ r ∧ r < 2*h.count ∧ a.c r < (childLayout h).cap r
  | .down r depth step => Stack h a u r (depth+1) ∧ AllRows h a u ∧ u.pc = l.seek ∧
      u.getReg .x4 = framePtr r ∧ 2 ≤ r ∧ r < h.count ∧
      a.c r < (childLayout h).cap r ∧ Idle a u r step
  | .scan r depth step off cur => Stack h a u r (depth+1) ∧ Others h a u r ∧
      u.pc = TopSeek.loc l.seek 24 ∧ 2 ≤ r ∧ r < h.count ∧
      a.c r < (childLayout h).cap r ∧ Scanning a u r step off cur ∧
      ∃ v, Lazy.Row v r step off ∧ Lazy.AtRow (Lazy.siteHeight l) v u r step off
  | .pair r depth _ _ => Stack h a u r (depth+1) ∧ Others h a u r ∧
      u.pc = TopSeek.loc l.seek 90 ∧ u.getReg .x4 = framePtr r ∧ 2 ≤ r ∧ r < h.count ∧
      a.c r < (childLayout h).cap r ∧ Rest h a u r ∧
      AtDepth (childLayout h) a.c (remaining h) (remaining h r - 1) (u.getReg .x17) ∧
      AtDepth (childLayout h) a.c (remaining h) (remaining h r - 1) (u.getReg .x18)

/-- The live predicate of the owner walk at one invocation. -/
def LiveAt (z tree : MachineState) (q : Hash) (mark : Mark) (fs : History Place)
    (i j : Nat) (p : Place) (t₀ : MachineState) : Live := fun b u =>
  ∃ (a : Account) (x : Cut),
    Physical (height p) q t₀ a u ∧ Retained z tree q mark fs i j p t₀ u ∧
    (if x.isOffer then OfferRegs t₀ u else TreeRegs u) ∧
    At (height p) (ownerTree p) (ownerTop p) a u x ∧
    OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat x.depth x.phase) b

end Alias29.U2752.LogCap.OwnerWalk
