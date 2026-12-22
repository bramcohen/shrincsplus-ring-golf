import Uniform2754LightSourceEither

/-! UNTESTED. `sourceSplit` is `sourceEither` with the two identical high price tiles factored out of the flag disjunction
and the paid tile (cheap on sparse low rows) tried before the dense first-price tile. `sourceSplit_eq` is the Boolean
identity `(F && H0 && H1) || (P && H0 && H1) = (P || F) && H0 && H1`, so `sources_of_split` gives the same `sources`
premise from the cheaper check. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad

/-- The either-flag check with the two high price tiles evaluated once, and the cheap paid tile tried before the dense
first tile; `&&` and `||` stop early. -/
def sourceSplit (A : BankLoad) (t : Fin 28) (first : Window → ℕ) (last : Bool → Window → ℕ)
    (k x : ℕ) : Bool :=
  ((((({ A with depth := 0 } : BankLoad).load t).inputs t).paidTile (t.val+1) first k x ||
      A.firstPriceTile t 0 first k x) &&
    A.priceTile t 0 (fun F => F.last false) (last false) k x) &&
  A.priceTile t 0 (fun F => F.last true) (last true) k x

theorem bool_share (F P H0 H1 : Bool) :
    ((F && H0 && H1) || (P && H0 && H1)) = ((P || F) && H0 && H1) := by
  cases F <;> cases P <;> cases H0 <;> cases H1 <;> rfl

theorem sourceSplit_eq (A : BankLoad) (t : Fin 28) (first : Window → ℕ) (last : Bool → Window → ℕ)
    (k x : ℕ) : sourceSplit A t first last k x = sourceEither A t first last k x := by
  unfold sourceSplit sourceEither sourceTile
  simp only [↓reduceIte, Bool.false_eq_true]
  exact (bool_share _ _ _ _).symm

theorem sources_of_split (A : BankLoad) (t : Fin 28) (first : Window → ℕ) (last : Bool → Window → ℕ)
    (ok : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, sourceSplit A t first last k x = true) :
    ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ u dLow dFalse dTrue,
      A.sourceTile t first last u dLow dFalse dTrue k x = true :=
  sources_of_either A t first last fun k hk x hx => by
    rw [← sourceSplit_eq]
    exact ok k hk x hx

#print axioms sourceSplit_eq
#print axioms sources_of_split
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
