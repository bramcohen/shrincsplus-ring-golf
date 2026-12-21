import Uniform2754HighEndpointWeightedWire

/-! Combine the two payment routes without a hypothesis about any
archived moment array. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

open OrbitLimits.Suffix.AnyCut.Forest.Physical
namespace Billing

theorem Checked.of_roles {l : List High} (h : Checked High.valid l)
    {proj : Selector} (roles : RoleInputs proj)
    (selected : ∀ k e j m, Link.Cell k e j m → proj k (e+1) j m →
      (⟨k,e+1,j,m.val+3,EndTable.endTicks k.val (e+1) j m.val⟩ : High) ∈ l)
    (ordered : ∀ k e j m, Link.Cell k e j m → ¬ proj k (e+1) j m →
      Link.cellWeight k e j * Link.physCost k (e+1) j m ≤
        (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2^20) :
    Link.EndpointPriced := by
  let O := fun (k : Fin 3) (n j : ℕ) (m : Fin 9) =>
    (EndTable.endTicks k.val n j m.val : ℚ) / 2^20
  exact Link.linkSuffices proj target moments O (projectedSound_of_roles roles)
    ordered (h.booked proj O selected (fun _ _ _ _ _ _ => le_rfl))

#print axioms Checked.of_roles
end Billing
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
