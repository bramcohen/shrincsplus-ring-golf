import HeavySitePlacement2752
import HeavyNearOrigin2752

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

theorem reflected {P S y L x : ℤ} (b : Bool)
    (sib : Geometry.same S (2*P+(!b).toNat))
    (point : Geometry.same (if !b then L*S-y+(L-1) else y-L*S) (1024+x))
    (lo : 0 ≤ x) (hi : x ≤ L) :
    ∃ z, 0 ≤ z ∧ z ≤ 2*L ∧ Geometry.same (y-2*L*P) (1024+z) := by
  have h : Geometry.same (L*S) (L*(2*P+(!b).toNat)) := by
    unfold Geometry.same at sib ⊢
    rw [Int.mul_emod,sib,← Int.mul_emod]
  unfold Geometry.same at h point ⊢
  cases b
  · refine ⟨2*L-x,by omega,by omega,?_⟩
    norm_num at h point
    rw [show L*(2*P+1) = 2*L*P+L by ring] at h
    omega
  refine ⟨x,lo,by omega,?_⟩
  norm_num at h point
  rw [show L*(2*P) = 2*L*P by ring] at h
  omega

theorem first_placed {i : ℕ} {x : ℤ} {y : Site}
    (lo : 0 ≤ x) (hi : x ≤ size i) (h : (firstFrame k r j).atSite i y (1024+x)) :
    placed (Event.path k r) j (i+1) y.val := by
  let p := Event.path k r
  have sib : Geometry.same (Sibling p j).val (2*((p.site j).val : ℤ)+(!(p.dir j)).toNat) := by
    cases eq : p.dir j <;> simp [Sibling,step,Geometry.same,eq] <;> omega
  apply Ledger.alternate_placed
  unfold Sieve.Columns.Alternate Geometry.alt
  rw [size_succ]
  exact reflected (y := y.val) (p.dir j) sib h lo hi

theorem passing_placed (a : Bucket q) (u : Term q)
    (h : passes (firstFrame k r j) (Event.tapes k a) (j+1) u) (i : Pick u.1 u.2.1) :
    pickAge u.1 u.2.1 i ≤ 8 ∧ placed (Event.path k r) j (pickAge u.1 u.2.1 i + 1)
      ((Event.tapes k a).pos (u.2.2 i) (j+1+pickAge u.1 u.2.1 i)).val := by
  refine ⟨?_,first_placed k r j (h i).1 (h i).2.1 (h i).2.2⟩
  cases i <;> simp only [pickAge] <;> omega
end NearArc

end MarkerTerms

#print axioms MarkerTerms.NearArc.reflected
#print axioms MarkerTerms.NearArc.first_placed
#print axioms MarkerTerms.NearArc.passing_placed
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
