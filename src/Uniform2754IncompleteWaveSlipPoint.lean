import Uniform2754IncompleteWavePoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
namespace Slip

def point (j : Fin n) (back : Prop) : Slip n → ℚ≥0
  | .empty => 1
  | .pick t _ => t.point back
  | .scale _ u | .side _ u => point j back u
  | .pair u v => if j ∈ u.names then point j back u else point j back v

theorem pointProd {w : Path} {B : ℕ} {R : Finset (Fin n)} {z : Slip n}
    (sub : R ⊆ z.names) (sep : z.separate) (ok : z.fits (siteTest p w B)) :
    (∏ j ∈ z.names, z.point j (j ∈ R)) = z.siteFee R := by
  induction z generalizing R with
  | empty => simp [names,siteFee]
  | pick t X => exact Test.pointProd sub (show siteTest p w B t X from ok)
  | side _ u ih | scale _ u ih => exact ih sub sep ok
  | pair u v ih jh =>
    rw [names,prod_union sep.2.2,siteFee,←ih inter_subset_right sep.1 ok.1,
      ←jh inter_subset_right sep.2.1 ok.2]
    congr 1
    · apply prod_congr rfl
      intro j hj
      simp [point,hj]
    apply prod_congr rfl
    intro j hj
    simp [point,hj,disjoint_right.mp sep.2.2 hj]

#print axioms pointProd
end Slip
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
