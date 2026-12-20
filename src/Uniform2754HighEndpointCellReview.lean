import Uniform2754HighEndpointMomentRoles
import Uniform2754HighEndpointRoleCollapse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open Cover Finset Contacts Batch Paired Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

/-! The cell bound (UNTESTED): `momentRoles` with the review's role counts `roleG`, scaled by the
cell weight `w <= T` and collapsed by `roleBill_le_review`.  The conclusion is the shape
`ProjectedSound` asks for at a cell, `cellWeight * physCost <= reviewProjected T M (e+1) j (m+3)`,
with `physCost` unfolded to `occurrenceCost (completeClass ..)`. -/

variable {k : Fin 3} {n j h : ℕ} {A : Ticket → Bucket n → Prop}

theorem cell_le_review (hj : j < 46) (hh : h ≤ 11) (c : Fin 9)
    (seen : ∀ b, Exposed k (j+1) (fun x => A x b))
    (needed : ∀ b x, completeClass j h hh c k n b x → A x b)
    (F : Ticket → ℕ → ℚ) (M : ℕ → ℚ) (Mnn : ∀ kk ≤ n, 0 ≤ M kk)
    (pay : ∀ x m, m ∈ sizes n h c → probability (bySize k x j h m (A x)) ≤
      ∑ c' ∈ range 3, ∑ kk ∈ range (n+1), roleG m c' kk * F x kk / 1024^c')
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => F x d) ≤ M d)
    (T w : ℚ) (hw0 : 0 ≤ w) (hwT : w ≤ T) :
    w * occurrenceCost (completeClass j h hh c) k n ≤
      Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link.reviewProjected
        T M n j (c.val + 3) :=
  (mul_le_mul_of_nonneg_left
    (momentRoles hj hh c seen needed roleG roleG_nonneg F M pay upper) hw0).trans
    (roleBill_le_review n j h c M Mnn T w hw0 hwT)

#print axioms cell_le_review
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
