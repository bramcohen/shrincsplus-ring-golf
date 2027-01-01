import SignLogCapReserveWitness2752
import SignLogCapMeterPrice2752
import SignLogCapLowerSupply2752
import SignLogCapWalkEntry2752
import SignLogCapWalkInit2752
import SignLogCapWalkEdgeOffer2752
import SignLogCapWalkEdgeBack2752
import SignLogCapWalkEdgeDown2752
import Top2752KeygenTieFull

/-! Total termination (census 7.7, 7.7.3, 7.7.3.3).

`Reserve.termination_of_witness` needs, for every hash `h` and input `x`,
one tree and mark with the top segment, the counted lower supply and the
owner continuation. The top comes from `packed_metered` (7.7.3.1),
the lower supply from `lower_supply` for every tree and mark (7.7.3.2),
and the owner from `OwnerStart.owner` applied to the walk (7.7.3.3).

Hypotheses of `termination_of_walk`:
* `key` : the key evidence (census 7.7.1, discharged elsewhere by
  `KeygenTie.keyEvidence`).
* `walk` : census row 7.7.3.3.2, the owner walk at the tree and mark of
  the top segment. It is the only open step, proved by
  `OwnerWalk.walk_of_edges` once the local edges are supplied. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open OwnerStart (Source Start Returned tip_inputs)
open Signer.Scan.Attached.Route (height)
open Signer.Scan.Stores.Menu (Table Degrees)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A local rule at a tree cut for one fixed installed start. -/
abbrev TreeEdgeAt (z tree : MachineState) (h : Hash) (mark : Mark) (fs : History Place)
    (i j : Nat) (p : Place) (t₀ : MachineState) (x : Cut) : Prop :=
  ∀ {a : Account} {u : MachineState} {b : Budget},
    Physical (height p) h t₀ a u →
    Retained z tree h mark fs i j p t₀ u →
    TreeRegs u →
    At (height p) (ownerTree p) (ownerTop p) a u x →
    OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat x.depth x.phase) b →
    Edge h (Returned z tree h mark fs i j p) (LiveAt z tree h mark fs i j p t₀) b u

/-- Local suppliers still to be integrated on the owner-walk port. -/
structure RemainingTreeEdges (z tree : MachineState) (h : Hash) (mark : Mark)
    (fs : History Place) (i j : Nat) (p : Place) (t₀ : MachineState) : Prop where
  seek : ∀ r depth, TreeEdgeAt z tree h mark fs i j p t₀ (.seek r depth)
  tip : Table t₀ → Degrees t₀ →
    ∀ r depth, TreeEdgeAt z tree h mark fs i j p t₀ (.tip r depth)
  pair : ∀ r depth step off, TreeEdgeAt z tree h mark fs i j p t₀ (.pair r depth step off)

theorem edge_of_live_at
    {z tree t₀ : MachineState} {h : Hash} {mark : Mark} {fs : History Place}
    {i j : Nat} {p : Place} {b : Budget} {u : MachineState}
    (rules : RemainingTreeEdges z tree h mark fs i j p t₀)
    (table : Table t₀) (degrees : Degrees t₀)
    (live : LiveAt z tree h mark fs i j p t₀ b u) :
    Edge h (Returned z tree h mark fs i j p) (LiveAt z tree h mark fs i j p t₀) b u := by
  obtain ⟨a, x, phys, ret, regs, cut, ok⟩ := live
  cases x with
  | rootFresh step => exact edge_fresh phys ret regs cut ok
  | rootPending step xs e => exact edge_pending phys ret regs cut ok
  | atOffer step xs e => exact edge_offer phys ret regs cut ok
  | back r depth step =>
      by_cases hr : r = 1
      · subst r
        exact edge_back_root phys ret regs cut ok
      · have lo : 1 ≤ r := cut.2.2.2.2.1
        have phase : (Cut.back r depth step).phase = .back := by
          cases r with
          | zero => rfl
          | succ r =>
              cases r with
              | zero => exact (hr rfl).elim
              | succ r => rfl
        simp only [Cut.depth, phase] at ok
        exact edge_back_deep (by omega) phys ret regs cut ok
  | seek r depth => exact rules.seek r depth phys ret regs cut ok
  | tip r depth => exact rules.tip table degrees r depth phys ret regs cut ok
  | down r depth step => exact edge_down phys ret regs cut ok
  | scan r depth step off cur => exact edge_scan phys ret regs cut ok
  | pair r depth step off => exact rules.pair r depth step off phys ret regs cut ok

end Alias29.U2752.LogCap.OwnerWalk

namespace Alias29.U2752.LogCap.Reserve
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog (image sub)
open Uniform2752.Digest (Mark)
open OwnerWalk (RemainingTreeEdges LiveAt)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

/-- The owner walk for every slot, at a tree and mark whose top segment
    holds. This is census row 7.7.3.3.2. -/
def WalkAtTop (h : Hash) (x : ShrincsGolf.Input sub.sizes .sign) : Prop :=
  ∀ tree mark, FixedSegment image h (PackedTopBack (initialState sub .sign x) tree mark)
      (Signer.Entry.treeState (initialState sub .sign x)) 609051 7299987591 →
    ∀ i j, OwnerStart.Walk (initialState sub .sign x) tree h mark i j

/-- The only remaining inputs are the local tree rules listed in
`RemainingTreeEdges`, at the same fixed start and top witness. -/
theorem walk_at_top_of_edges (h : Hash) (x : ShrincsGolf.Input sub.sizes .sign)
    (rules : ∀ tree mark i j fs p s t₀,
      OwnerStart.Source (initialState sub .sign x) tree h mark fs i j p s →
      OwnerStart.Start (initialState sub .sign x) tree h mark fs i j p s t₀ →
      RemainingTreeEdges (initialState sub .sign x) tree h mark fs i j p t₀) :
    WalkAtTop h x := by
  intro tree mark _ i j
  apply OwnerWalk.walk_of_edges
  intro fs p s t₀ source st
  obtain ⟨table, degree, _⟩ := OwnerStart.tip_inputs st.search
  exact ⟨LiveAt _ _ _ _ _ _ _ _, OwnerWalk.live_at_start source st,
    fun _ _ live => OwnerWalk.edge_of_live_at (rules tree mark i j fs p s t₀ source st)
      table degree live⟩

/-- Census 7.7.3: one common tree and mark give the whole witness. -/
theorem witness_of_walk (h : Hash) (x : ShrincsGolf.Input sub.sizes .sign)
    (walk : WalkAtTop h x) : Witness h x := by
  obtain ⟨tree, mark, top⟩ := BootProof.packed_metered x.1 x.2 h
  refine ⟨tree, mark, top, fun i j l => ?_, fun i j => ?_⟩
  · exact SignerLog.Scan.Offers.lower_supply _ tree h mark i j l
  · exact OwnerStart.owner (walk tree mark top i j)

/-- Census 7.7: total termination on every hash and input. -/
theorem termination_of_walk {A : Type} (key : KeyEvidence images2752 A)
    (walk : ∀ h x, WalkAtTop h x) : sub.Termination :=
  termination_of_witness key fun h x => witness_of_walk h x (walk h x)

/-- CERT.8 assembly with the installed keygen evidence. -/
theorem images2752_termination_of_walk (walk : ∀ h x, WalkAtTop h x) :
    images2752.Termination :=
  termination_of_walk KeygenTie.keyEvidence walk

#print axioms walk_at_top_of_edges
#print axioms images2752_termination_of_walk
#print axioms witness_of_walk
#print axioms termination_of_walk
end Alias29.U2752.LogCap.Reserve
