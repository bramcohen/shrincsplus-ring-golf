import Uniform2754IncompleteD1CloseNumerator
import Uniform2754IncompleteD1CloseChannels

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide.Thinning
set_option Elab.async false

def closeTargets (r : Row) (t : ℕ) (s : ℕ → State) (q : ℕ) :=
  (range (q+1)).biUnion fun k =>
    ((strictMoves r t (s k)).map (target r t (s k) (s k).marks)).toFinset

theorem closeProduct {r : Row} {t : ℕ} (close : closing r t = true)
    (s : ℕ → State) (q : ℕ) (hi : q ≤ 28) (m : ℕ → ℕ)
    (after : ℕ → State) (reset : ∀ k ≤ q, m k ≠ 0 → (s k).reset r t = after k)
    (size : ∀ k ≤ q, m k ≠ 0 → (after k).marks.active.length ≤ k)
    (center : ∀ k ≤ q, m k ≠ 0 → (after k).center = k)
    (f : State → ℚ) :
    ∑ k ∈ range (q+1), (m k : ℚ) * step rankPrice r t f (s k) =
      (∑ y ∈ closeTargets r t after q, ∑ j ∈ range (q+1),
        (strictThin q (fun k => m k * numeratorAt r t (after k) y) j : ℚ) *
          (1 / 2^128 * f (addState j y))) +
      ∑ k ∈ range (q+1), (m k : ℚ) * closingValue r t f (after k) k := by
  refine closeChannels (closeTargets r t after q) close s q m after reset size center
    (fun y k => numeratorAt r t (after k) y) (fun _ => 1 / 2^128) id ?_ f
  intro k hk nz pos g
  have e := center k hk nz
  apply closeByDestination close (by omega) (by omega)
  intro v hv
  exact mem_biUnion.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩)⟩

#print axioms closeProduct
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
