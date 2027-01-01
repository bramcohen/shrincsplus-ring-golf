import Uniform2752NonceAcrossOffer

/-! NonceTrackedBoundary2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap.OwnerPass (ownerRegion regionFrame credit)
open Alias29.U2752.Retained (Kept)
open Issue (ownerStop Prefix)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000


open Stores.Owner (Height)
open Cache (Slot)

structure PublicWalk (h g : Hash) (p : Place) (s t u v : MachineState) (n : ℕ) : Prop where
  left : StableWords s u
  right : StableWords t v
  physicalRun : ∃ i, good h ownerStop (.leaf p) s u i ∧ i ≤ n
  publicRun : ∃ j, (∀ {d : Height} (K : Slot d → Prop), GoodAt p g K t v j) ∧ j ≤ n

variable {s t u v a b : MachineState} {h g : Hash} {p : Place} {n : ℕ}

theorem PublicWalk.base (f : PublicWalk h g p s t u v n) :
    OwnerWalkFor h g p s t u v n := by
  obtain ⟨j,run,le⟩ := f.publicRun
  exact ⟨f.left,f.right,f.physicalRun,j,
    (run (d := Attached.Route.height p) (fun _ => True)).forget,le⟩

theorem PublicWalk.held (f : PublicWalk h g p s t u v n) (k : Held a b s t) :
    Held a b u v := f.base.held k

theorem PublicWalk.ordinary {i j : ℕ} (h g : Hash) (p : Place)
    (left : StableWords s u) (right : StableWords t v)
    (l : Steps image s i i u) (r : Steps image t j j v) (li : i ≤ n) (rj : j ≤ n)
    (out : ¬ Direct.inside Issue.OwnerExit.windows u.pc) (same : v.pc = u.pc) :
    PublicWalk h g p s t u v n := by
  have dry := drySteps (Issue.OwnerExit.stopped g r (by rw [same]; exact out)) r
  have first := drySteps (Issue.OwnerExit.stopped h l out) l
  exact ⟨left,right,⟨i,⟨first.1,[],first.2,by simp⟩,li⟩,j,fun {_} _ => GoodAt.dry dry,rj⟩

theorem publicRowUpper {j n : Nat} (hi : j < n) : j < 2*n := by
  rw [Nat.two_mul]
  exact Nat.lt_of_lt_of_le hi (Nat.le_add_right n n)

#print axioms publicRowUpper
#print axioms PublicWalk.base
#print axioms PublicWalk.held
#print axioms PublicWalk.ordinary
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
