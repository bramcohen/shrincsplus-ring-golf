import Uniform2754OrdinaryHistoryProbeOwnerContract
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Signed
variable {D : Type} [DecidableEq D] {d : D} {S V : Finset D}

abbrev Prices := List (ℚ × ℚ)

def paid (g : D → ℚ × ℚ) (V : Finset D) : List D → ℚ
  | [] => 1
  | d::L => if d ∈ V then (g d).2 * paid g V L else paid g V L

def keep (g : D → ℚ × ℚ) (V : Finset D) : List D → Prices
  | [] => []
  | d::L => if d ∈ V then keep g V L else g d :: keep g V L

theorem peel (g : D → ℚ × ℚ) (V : Finset D) (L : List D) (R : Prices)
    (f : ℕ → ℚ) (n : ℕ) (b : ℚ) :
    mix (L.map (booked g V)) (fun i => b*mix R f i) n =
    b * paid g V L * mix (keep g V L ++ R) f n := by
  induction L generalizing n with
  | nil => simp [mix,paid,keep]
  | cons d L ih =>
    by_cases e : d ∈ V
    · rw [List.map_cons,mix,paid,keep,if_pos e,if_pos e,ih,booked,if_pos e]
      dsimp;ring
    rw [List.map_cons,mix,paid,keep,if_neg e,if_neg e,ih,ih,booked,if_neg e,
      List.cons_append,mix]
    ring

#print axioms peel
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
