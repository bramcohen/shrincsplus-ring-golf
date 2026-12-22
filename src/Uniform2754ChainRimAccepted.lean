import Uniform2754ChainRimBridge
import Uniform2754OrdinaryHistoryProbePickGuide

namespace Uniform2754
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

/-- The exact part of the signed replay used by the warm price conversion.
Only six rows through total degree 28 enter the conversion. -/
def WarmReplay : Prop :=
  ∀ c j : ℕ, c < 6 → c+j ≤ 28 →
    RimArithmetic.numerator c j = (Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.get
      (lookup RimArithmetic.candidate78 c) j : ℤ)

end Uniform2754

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Pool Signed Reentry.Uniform2754.HighSource.Rolling RimArithmetic
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Wide.History2754.Witness.Discount Assignment Pool.BatchData Finset
open scoped Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000
noncomputable section

theorem finalPrice (replay : _root_.Uniform2754.WarmReplay) (c i : ℕ) (hi : c+i ≤ 28) :
    rateTable c i = price c i := priceEq replay c i hi

theorem netLength {n : ℕ} (first : Bool) (fee : Fin n → Bool → ℚ) :
    (netList first fee).length = n := by
  induction n generalizing first with
  | zero => rfl
  | succ n ih => rw [netList,List.length_cons,ih]

theorem exactNet [verified : Fact _root_.Uniform2754.WarmReplay] {n c : ℕ} (fee : Fin n → Bool → ℚ) (h : c+n ≤ 28) :
    mix (netList true fee) (rateTable c) 0 = mix (netList true fee) (price c) 0 := by
  apply mixAgree
  intro j hj
  rw [netLength] at hj
  exact finalPrice verified.out c j (by omega)

variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D]
    {r : H → Choice} {b : H → Run}
    (d : Fin 4) (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
    (early late : Chart) (u : ℕ) (g : H → Status)

def rawRow (y : Named D early.D late.D r b) (order : bookings g r b) :=
  let label (i : Fin (Fintype.card (darkLabels g r b))) :=
    ((Fintype.equivFin (darkLabels g r b)).symm (order i)).val
  netList true (fun i => unitFee d root score early late y u g (label i))

def chargeRow (y : Named D early.D late.D r b) (order : bookings g r b) :=
  mix (rawRow d root score early late u g y order)
    (price (Fintype.card {j : H // BatchData.active g r b j})) 0

theorem rowEq [Fact _root_.Uniform2754.WarmReplay] (bound : Fintype.card H ≤ 28) (y : Named D early.D late.D r b)
    (order : bookings g r b) :
    numericFee d root score early late u g y order =
      chargeRow d root score early late u g y order := by
  unfold numericFee chargeRow rawRow
  apply exactNet
  unfold darkLabels
  rw [Fintype.card_subtype_compl]
  have ha := Fintype.card_subtype_le (BatchData.active g r b)
  omega

theorem accept [Fact _root_.Uniform2754.WarmReplay] (bound : Fintype.card H ≤ 28) (sort : Named D early.D late.D r b → bookings g r b)
    (v : ℚ) (h : (∑ y,chargeRow d root score early late u g y (sort y)) ≤ v) :
    best d root score early late u g r b ≤ v := by
  apply (bestIff _ _ _ _ _ _ _ _ _ _).mp
  refine ⟨sort, ?_⟩
  simp only [rowEq d root score early late u g bound]
  exact h

#print axioms accept
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
