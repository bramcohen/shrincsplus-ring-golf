import Uniform2754HighSourceOrderedEventOrdMarkerLinear

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker
namespace Expansion
variable {w : Mark → ℚ} {f : Value} {m : Mark → Value}

theorem one (R : Schedule) (ds : List (Fin 4)) {n : ℕ}
    (h : ∀ x i, i ≤ n+1 → Expansion w (f x i) (fun a => m a x i)) :
    ∀ s x, Expansion w (roll R f ds s x n) (fun a => roll R (m a) ds s x n) := by
  induction ds with
  | nil =>
    intro s x
    cases s
    · exact h x n (by omega)
    · exact h x (n+1) le_rfl
    exact h x n (by omega)
  | cons d ds ih =>
    intro s x
    cases s
    · exact (((ih .active x).mul (R d).stay_nn).add
        ((ih .active (paid d x)).mul (R d).resolve_nn)).add
        ((ih .companion x).mul (R d).arrive_nn)
    · exact (((ih .companion (paid d x)).add
        (ih .spent (paid d x))).half).mul (R d).scale_nn
    exact (ih .spent x).mul (R d).scale_nn

theorem many (rs : List Schedule) (x : Res) (n : ℕ)
    (h : ∀ y i, i ≤ n+rs.length → Expansion w (f y i) (fun a => m a y i)) :
    Expansion w (groupPrice f rs x n) (fun a => groupPrice (m a) rs x n) := by
  induction rs generalizing n x with
  | nil => exact h x n (by simp)
  | cons R rs ih =>
    refine one (f := groupPrice f rs) (m := fun a => groupPrice (m a) rs)
      R [0,1,2,3] (n := n) ?_ .active x
    intro y i hi
    apply ih
    intro z j hj
    exact h z j (by simp only [List.length_cons]; omega)

#print axioms many
end Expansion
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
