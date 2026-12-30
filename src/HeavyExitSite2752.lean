import HeavyExitNormal2752
import HeavyNearSource2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open Target Target.Owners
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (orient same size size_succ)
namespace NearArc
variable {q : ℕ} (k : Fin 3) (r : Ticket) (j : ℕ)

open Donor

theorem central_release (p u : Path) (t s dst : ℕ) (eq : u.site t = p.site t) :
    adjacentRelease p ⟨t+1,s,(u.site (t+1)).val,dst⟩ := by
  change ∃ x ≤ 2, ((u.site (t+1)).val + 1) % 2049 = ((p.site (t+1)).val + x) % 2049
  rw [u.follows,p.follows,eq]
  refine ⟨(u.dir t).toNat + (!p.dir t).toNat,?_,?_⟩ <;>
    cases u.dir t <;> cases p.dir t <;> simp [step] <;> omega

theorem near_release (p u : Path) (t s dst : ℕ)
    (eq : u.site t = source (p.site t) (p.dir t)) (bit : u.dir t = p.dir t) :
    adjacentRelease p ⟨t+1,s,(u.site (t+1)).val,dst⟩ := by
  change ∃ x ≤ 2, ((u.site (t+1)).val + 1) % 2049 = ((p.site (t+1)).val + x) % 2049
  rw [u.follows,p.follows,eq,bit]
  refine ⟨2*(p.dir t).toNat,?_,?_⟩ <;>
    cases p.dir t <;> simp [step,source] <;> omega
end NearArc

end MarkerTerms

#print axioms MarkerTerms.NearArc.central_release
#print axioms MarkerTerms.NearArc.near_release
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
