import Uniform2752NoncePairMembers

/-! Derive every live rank visit from examined quarters and the supplier requests. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

open _root_.Alias29.U2752.Signer.MenuChain (Triple unpack absorb)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Fill)
open _root_.Alias29.Images.FieldTree (or57')


open Physical (Slot nextSlot child)
open Installed (MiddleVisit Menu)
open Installed.Supplier (Var)
variable {p : P} {L : Vectors} {m : Menu Var} {g : Hash} {o : Owner p} {t : Fin 6}

def QuarterCoverage (yes : L.success p) (exam : Nonces p → Prop) : Prop :=
  ∀ o (t : Fin 6) (h : 2 ≤ t.val) (i : Rank p t), yes.choose.2.2.present o t i → exam (cell o h i)

variable {H : Ring → Word} {v : Tuple p} {exam : Nonces p → Prop}
    (vis : m.visits = L.reads.requests.cache.examined)
    (act : L.reads.requests.cache.active p) (active : m.active p)
    (yes : L.success p) (eq : L p = labels p H v) (cover : QuarterCoverage yes exam)

include vis active eq cover in
theorem quarterMembers (h : 2 ≤ t.val) (i : Rank p t) (mem : yes.choose.2.2.present o t i) :
    QuarterVisits H v (MiddleVisit m g) exam (cell o h i) := by
  refine ⟨cover o t h i mem,?_⟩
  apply trailMembers vis yes active i mem H 1 (siteIndex p (qs o t h)) (qs o t h).isLt
    (project (v (cell o h i))) (fun d _ => decodeQ o h d)
  intro d
  rw [eq,labels,dif_neg (Nat.not_lt.mpr h)] <;> rfl

include vis act active eq cover in
theorem rankMembers (i : Rank p t) (mem : yes.choose.2.2.present o t i) :
    RankVisits H v (MiddleVisit m g) exam o t i := by
  unfold RankVisits
  split
  · rename_i h
    refine ⟨?_,?_,?_⟩
    · intro b
      exact quarterMembers vis active yes eq cover
        (t := Width.child t h b) (by simp only [Width.child]; omega)
        (branchIndex h i b) (Snapshot.presentBranch h i mem b)
    · have pair := pairMember (g := g) vis act active yes h i mem
      rw [eq,tipValue,tipValue] at pair
      exact pair
    · have fit : (halfSite (hs o t h)).val < 2 * owners p := by
        change 2*o.val+t.val < 2 * owners p
        have bound := ownerLt o
        omega
      apply trailMembers vis yes active i mem H 0 (halfSite (hs o t h)) fit
        (project (H (pairRead o H v h i))) (decodeH o h)
      intro d
      rw [eq,labels,dif_pos h] <;> rfl
  · rename_i no
    exact quarterMembers vis active yes eq cover (Nat.le_of_not_lt no) i mem

#print axioms quarterMembers
#print axioms rankMembers


end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
