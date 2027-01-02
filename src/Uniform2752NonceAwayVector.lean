import Uniform2752NonceActiveVector

/-! Compare trial vectors at every position outside the changed leaf. See NonceCount2752.md. -/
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


open _root_.Alias29.U2752.MaskClasses (row2752)
open _root_.Uniform2752.GiveUp.LogRows.Orders.OwnerModel (Atom)
variable {p z : P} {g q : Hash} {D : Finset Query}

theorem ringRowAt (r : Ring) (pos : r.p = widen (packed z)) :
    row2752 (ringQuery r) = some (.leaf z) := by
  obtain ⟨x,j,s,d,n,l,u⟩ := r
  change x = _ at pos
  subst x
  exact Atom.row z (.ring j s d n l u)

theorem vectorAway (hb : Bank.book ⊆ D) (sk : SecretKey) (ne : z ≠ p)
    (same : ∀ a ∈ D, Away p a → g a = q a) :
    vectorAt z (physicalZeros sk g z) g = vectorAt z (physicalZeros sk q z) q := by
  have word (r : Ring) (pos : r.p = widen (packed z)) : g (ringQuery r) = q (ringQuery r) := by
    apply same _ (hb (Bank.included rfl))
    intro e
    have eq := Option.some.inj ((ringRowAt r pos).symm.trans e)
    exact ne (Uniform2752.Reuse.Mask.Addr.leaf.inj eq)
  have stab : LeafStable z (fun r => g (ringQuery r)) (fun r => q (ringQuery r)) :=
    fun r pos _ => word r pos
  have tup : (fun i => g (ringQuery (packets z (physicalZeros sk q z) i))) =
      (fun i => q (ringQuery (packets z (physicalZeros sk q z) i))) :=
    funext fun i => word _ rfl
  rw [localZeros hb (readsOff ne same) sk,vectorAt,vectorAt,leafLabels stab,tup]

#print axioms ringRowAt
#print axioms vectorAway

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
