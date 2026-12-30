import ReaderOwnerProfiles2752
import SignLogCapChildPhysicalRoot2752

/-! Obtain the global tip witness from both root children before using it.
See ReaderOwnerLayer2752.md. -/
noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel.OwnerLayer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (tipValue joinValue joinHeader)
open Alias29.U2752.Signer.Scan.Stores.Menu (High)
open Alias29.U2752.Signer.Scan.Stores.Owner (Height)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy (sameTag)
open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows (Installed childLayout rowTag selectByte)
open Alias29.U2752.SignerLog (Keys)
open Alias29.Shortage (Ans)
open Uniform2752.Digest (Place)
open Uniform2754.Calls (halves)
open Uniform2754.Calls.Wire (rootCount)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
variable {Q : Type} {p : Place} {f : Hash} {s : MachineState} {L : Inputs}
    {e : Atom ↪ Q} {z : Q → Ans} {h : Height} {i d k j : ℕ}

def fixedModel (h : Height) (L : Inputs) (e : Atom ↪ Q) : RootModel Q Label 0 :=
  model h.count ((fixedPorts L h).trans e)

theorem bothRows (a : Access p f s L e z) {X : OwnerLayer 1 k} (agree : Transfers a h X)
    (count : h.count = 2*2^k) {xs ys : List Label}
    (l : X.evaluate 0 (by decide) e z = some xs) (r : X.evaluate 1 (by decide) e z = some ys) :
    ∃ tips : Installed.TipUnique h f s,
      ((a.data tips).rows 2).evalPhys f = some xs ∧ ((a.data tips).rows 3).evalPhys f = some ys := by
  obtain ⟨lc,leval⟩ := agree 0 (by decide) xs l
  obtain ⟨rc,reval⟩ := agree 1 (by decide) ys r
  obtain ⟨input,high⟩ := a.high
  have tips : Installed.TipUnique h f s := by
    apply tipDistinct a.read a.pos a.loads high
    intro o lo
    by_cases cut : o.val < 2^k
    · exact lc o (by simp) (by simpa using cut)
    · exact rc o (by simpa using Nat.le_of_not_gt cut) (by rw [count] at lo; exact lo)
  exact ⟨tips,leval tips,reval tips⟩

theorem Access.rows (a : Access p f s L e z) {xs ys : List Label}
    (l : (fixedModel h L e).left.evalPhys z = some xs)
    (r : (fixedModel h L e).right.evalPhys z = some ys) :
    ∃ tips : Installed.TipUnique h f s,
      ((a.data tips).rows 2).evalPhys f = some xs ∧ ((a.data tips).rows 3).evalPhys f = some ys := by
  cases h
  · exact bothRows a (transfers16 a) (by decide) l r
  · exact bothRows a (transfers32 a) (by decide) l r
  · exact bothRows a (transfers64 a) (by decide) l r

theorem Access.raw (a : Access p f s L e z)
    (good : ((fixedModel h L e).rootOf z).Good 0) :
    ∃ tips : Installed.TipUnique h f s,
      (a.data tips).root.rawPhys f = (fixedModel h L e).rawPhys z := by
  obtain ⟨xs,ys,l,r,_⟩ := (fixedModel h L e).good_no_twins z good
  obtain ⟨tips,pl,pr⟩ := a.rows (h := h) l r
  refine ⟨tips,?_⟩
  rw [(fixedModel h L e).rawPhys_some z xs ys l r,
    (a.data tips).root.rawPhys_some f xs ys pl pr]
  rfl

theorem Access.root (a : Access p f s L e z)
    (good : ((fixedModel h L e).rootOf z).Good 0) (ok : ¬ (fixedModel h L e).ovfOf z) :
    ∃ A : Installed.Data h f s,
      A.root.rootOf f = (fixedModel h L e).rootOf z ∧
      (A.root.rootOf f).Good 0 ∧ ¬ A.root.ovfOf f := by
  obtain ⟨tips,eq⟩ := a.raw good
  refine ⟨a.data tips,?_,?_,?_⟩
  · unfold RootModel.rootOf
    rw [eq]
  · unfold RootModel.rootOf
    rw [eq]
    exact good
  · unfold RootModel.ovfOf
    rw [eq]
    exact ok

#print axioms bothRows
#print axioms Access.rows
#print axioms Access.raw
#print axioms Access.root
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel.OwnerLayer
end
