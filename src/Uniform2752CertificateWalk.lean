import SignLogCapTotalTermination2752
import SignLogCapWalkInit2752
import SignLogCapWalkEdgePair2752
import SignLogCapWalkEdgeRoot2752
import SignLogCapWalkEdgeBack2752

/-! Universal owner walk for CertificateInputs2752. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.Owner
open Signer.Scan.Attached.Route (height)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open OwnerStart (Returned Source Start)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

private theorem lift_edge {h : Hash} {done : MachineState → Prop} {L L' : Live}
    {b : Budget} {u : MachineState} (inc : ∀ b u, L b u → L' b u)
    (e : Edge h done L b u) : Edge h done L' b u := by
  cases e with
  | finish out => exact .finish out
  | step tag n next pay pos run =>
    refine .step tag n next pay pos ?_
    exact run.bind (b' := 0) (o' := 0) fun v hv => .next (hv.imp_right (inc next v))

/-- CERT.8.2.4.6. The next entry may differ after the offer resumes. -/
def OfferEdge : Prop :=
  ∀ {z tree entry u : MachineState} {h : Hash} {mark : Mark} {fs : History Place}
    {i j step : Nat} {p : Place} {a : Account} {b : Budget} {xs : List Word} {cursor : Word},
    Signer.Scan.Stores.Menu.Table entry → (∀ k < 2, Signer.MenuMiss.degree entry k ≤ 7) →
    Physical (height p) h entry a u → Retained z tree h mark fs i j p entry u →
    OfferRegs entry u →
    At (height p) (ownerTree p) (ownerTop p) a u (.atOffer step xs cursor) →
    OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat 0 .atOffer) b →
    Edge h (Returned z tree h mark fs i j p) (LivePlus z tree h mark fs i j p) b u

/-- The scan exhaustion cut has its own reserve. -/
def DownEdge : Prop :=
  ∀ {z tree entry u : MachineState} {h : Hash} {mark : Mark} {fs : History Place}
    {i j r depth step : Nat} {p : Place} {a : Account} {b : Budget},
    Physical (height p) h entry a u → Retained z tree h mark fs i j p entry u →
    TreeRegs u → At (height p) (ownerTree p) (ownerTop p) a u (.down r depth step) →
    OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat (depth+1) .down) b →
    Edge h (Returned z tree h mark fs i j p) (LiveAt z tree h mark fs i j p entry) b u

theorem progress_plus (offer : OfferEdge) (down : DownEdge)
    {z tree : MachineState} {h : Hash} {mark : Mark} {fs : History Place}
    {i j : Nat} {p : Place} (b : Budget) (u : MachineState)
    (live : LivePlus z tree h mark fs i j p b u) :
    Edge h (Returned z tree h mark fs i j p) (LivePlus z tree h mark fs i j p) b u := by
  obtain ⟨entry, tab, degree, a, x, phys, ret, regs, cut, ok⟩ := live
  have inc : ∀ b u, LiveAt z tree h mark fs i j p entry b u →
      LivePlus z tree h mark fs i j p b u :=
    fun _ _ e => ⟨entry, tab, degree, e⟩
  cases x with
  | rootFresh _ => exact lift_edge inc (edge_fresh phys ret regs cut ok)
  | rootPending _ _ _ => exact lift_edge inc (edge_pending phys ret regs cut ok)
  | atOffer _ _ _ => exact offer tab degree phys ret regs cut ok
  | seek _ _ => exact lift_edge inc (edge_seek phys ret regs cut ok)
  | tip _ _ => exact lift_edge inc (edge_tip phys ret regs cut ok tab degree)
  | scan _ _ _ _ _ => exact lift_edge inc (edge_scan phys ret regs cut ok)
  | down _ _ _ => exact lift_edge inc (down phys ret regs cut ok)
  | pair r _ _ _ =>
    by_cases deep : 4 ≤ r
    · exact lift_edge inc (edge_pair_deep phys ret regs cut ok deep)
    · exact lift_edge inc (edge_pair_indexed phys ret regs cut ok (Nat.lt_of_not_le deep))
  | back r depth step =>
    match r with
    | 0 =>
      have bad : 1 ≤ (0 : Nat) := (show 1 ≤ (0 : Nat) from by obtain ⟨_, _, _, _, lo, _⟩ := cut; exact lo)
      omega
    | 1 => exact lift_edge inc (edge_back_root phys ret regs cut ok)
    | n+2 => exact lift_edge inc (edge_back_deep (r := n+2) (by omega) phys ret regs cut ok)

def InitialLive : Prop :=
  ∀ {z tree s t : MachineState} {h : Hash} {mark : Mark} {fs : History Place}
    {i j : Nat} {p : Place}, Source z tree h mark fs i j p s →
    Start z tree h mark fs i j p s t →
    LivePlus z tree h mark fs i j p (budget (height p).value.toNat) t

theorem walk_at_top_of_edges (initial : InitialLive) (offer : OfferEdge) (down : DownEdge) :
    ∀ h x, Reserve.WalkAtTop h x := by
  intro h x tree mark _ i j
  apply walk_of_edges
  intro fs p s t source start
  exact ⟨LivePlus (initialState SignerLog.sub .sign x) tree h mark fs i j p,
    initial source start, progress_plus offer down⟩

theorem walk_with_initial (offer : OfferEdge) (down : DownEdge) :
    ∀ h x, Reserve.WalkAtTop h x :=
  walk_at_top_of_edges (fun src st => live_at_initial_and_budget_hook src st) offer down

#print axioms walk_at_top_of_edges
#print axioms walk_with_initial
end Alias29.U2752.LogCap.OwnerWalk
