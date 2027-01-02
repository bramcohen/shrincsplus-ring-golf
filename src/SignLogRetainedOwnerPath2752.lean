import SignLogRetainedOwnerIndex2752

/-! See SignLogRetainedOwnerPath2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (bump beginAt endAt limitAt)
open Signer.OwnerTip (w read small)
open WordMem
variable {h : Height} {s t u : MachineState} {A c d f : ℕ → ℕ}
  {j i k b : ℕ} {B : (ℕ → ℕ) → MachineState → ℕ → ℕ → Prop}
open Uniform2752.Digest (Place)
open PathWire (profile owner observed)
open OwnerPath (top chosen sibling)
open Attached.Route (height)
open Verifier.PathBudget (width repeats start)
open Verifier.Descriptors (profileIndex)
variable {K : Fin 4} {m R : ℕ} {x : Paid} {L : Finset (Cache.Slot h)}
variable {entry call ringState out : MachineState} {r : Retained x entry call ringState s out}
open Stores.Owner.LogRows (rootTag)

def OwnerAt (x : Paid) (A c : ℕ → ℕ) (s : MachineState) (m : ℕ) : Prop :=
  let ps := observed (profile x.p) x.rowIndex s
  At A c (2*paidRow x (m+1)) (ps m).1 ∧
  At A c (2*paidRow x (m+1)+1) (ps m).2

theorem OwnerAt.selected (atPair : OwnerAt x A c s m) (le : m ≤ OwnerPath.top (PathWire.owner (profile x.p))) :
    At A c (paidRow x m) (chosen x.rowIndex m (observed (profile x.p) x.rowIndex s)) := by
  have bit := ownerBit (PathWire.owner_bound x.a (profile x.p)) le
  change OwnerPath.bit x.rowIndex m = 0 ↔ x.rowIndex / 2^m % 2 = 0 at bit
  have step : paidRow x m = 2*paidRow x (m+1)+x.rowIndex / 2^m % 2 :=
    ownerStep _ _ le
  rw [chosen,step]
  split
  next yes =>
    rw [bit.mp yes,Nat.add_zero]
    exact atPair.1
  next no =>
    have ne := mt bit.mpr no
    rw [show x.rowIndex / 2^m % 2 = 1 by omega]
    exact atPair.2

theorem OwnerView.atPair (view : OwnerView x A c L s) (eq : h = height x.p)
    (le : m ≤ OwnerPath.top (PathWire.owner (profile x.p))) : OwnerAt x A c s m := by
  let D := OwnerPath.top (PathWire.owner (profile x.p))
  suffices walk : ∀ n j : ℕ, j+n = D → OwnerAt x A c s j from
    walk (D-m) m (by unfold D; omega)
  intro n
  induction n with
  | zero =>
    intro j e
    have same : j = OwnerPath.top (PathWire.owner (profile x.p)) := e
    rw [same]
    dsimp only [OwnerAt]
    rw [paidTop x,PathWire.observed_top]
    exact ⟨view.first,view.second⟩
  | succ n ih =>
    intro j e
    have le' : j+1 ≤ OwnerPath.top (PathWire.owner (profile x.p)) := by change j+n.succ = OwnerPath.top (PathWire.owner (profile x.p)) at e; omega
    have prev := (ih (j+1) (by omega)).selected le'
    obtain ⟨lo,_,hi⟩ := paidRange x le'
    have pair := prev.pair view.lane (by omega) (by rw [eq]; exact hi (by omega))
    rw [PathWire.observed_next (by omega : j < OwnerPath.top (PathWire.owner (profile x.p)))] at pair
    exact pair

theorem OwnerView.tipSite (view : OwnerView x A c L s) (eq : h = height x.p) :
    TipRead x.h x.p h L s (h.count+x.rowIndex)
      (chosen x.rowIndex 0 (observed (profile x.p) x.rowIndex s)) := by
  have slot := (view.atPair eq (Nat.zero_le _)).selected (Nat.zero_le _)
  have bound := (paidRange x (Nat.zero_le _)).2.1
  rw [paidTip,← eq] at slot bound
  exact view.origins.tipRead view.lane.layout (by omega) bound slot

theorem OwnerView.parent (view : OwnerView x A c L s) (eq : h = height x.p)
    (lt : m < OwnerPath.top (PathWire.owner (profile x.p))) :
    InnerRead x.h x.p h s (paidRow x (m+1))
      (chosen x.rowIndex (m+1) (observed (profile x.p) x.rowIndex s)) := by
  have le : m+1 ≤ OwnerPath.top (PathWire.owner (profile x.p)) := lt
  have slot := (view.atPair eq le).selected le
  obtain ⟨lo,_,hi⟩ := paidRange x le
  exact view.origins.inner view.lane.layout (by omega) (by rw [eq]; exact hi (by omega)) slot

#print axioms OwnerAt.selected
#print axioms OwnerView.atPair
#print axioms OwnerView.tipSite
#print axioms OwnerView.parent
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
end
