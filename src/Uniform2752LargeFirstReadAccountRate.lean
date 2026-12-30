import Uniform2752LargeFirstReadBasicLimit
import Uniform2752LargeFirstReadPaidIncoming

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Board

variable {H N : Type} {h : ℕ} {t : Timeline} {c : Change} {B : Finset (ℕ × ℕ)}
    [Fintype H] [Fintype N] [DecidableEq H] [DecidableEq N] {U : Finset ℕ}
local notation "X" => Board t c H (Keys B) N h

def guarded : X → Bool
  | .inl (.inr (.inr _)) => true
  | _ => false

variable (loc : Board t c H (Keys B) N h → Interval) (baseRate : Board t c H (Keys B) N h → ℚ) (first : Bool → ℕ → ℚ)
    (a : ℕ → ℕ × ℕ → ℚ)

def firstExtra (z : X) : ℚ :=
  if (loc z).continued then 0 else first (guarded z) (loc z).start / Retained.Prefix.scale (loc z)

def ordinaryExtra (U : Finset ℕ) (z : X) : ℚ :=
  ∑ i : ↥U, ∑ y, fromPaid (a i.val) y * excess loc y z

def fullRate (U : Finset ℕ) (z : X) :=
  baseRate z + firstExtra loc first z + ordinaryExtra loc a U z

theorem firstExtra_nn (hf : ∀ g s, 0 ≤ first g s) (z : X) : 0 ≤ firstExtra loc first z := by
  unfold firstExtra
  split
  · exact le_rfl
  exact div_nonneg (hf _ _) (by unfold Retained.Prefix.scale; positivity)

theorem fullRate_nn (hb : ∀ z, 0 ≤ baseRate z) (hf : ∀ g s, 0 ≤ first g s)
    (ha : ∀ s i, 0 ≤ a s i) (z : X) : 0 ≤ fullRate loc baseRate first a U z :=
  add_nonneg (add_nonneg (hb _) (firstExtra_nn loc first hf z))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (fromPaid_nn (ha _) _) (excess_nn ..))

theorem fullRate_continued (z : X) (cont : (loc z).continued = true) :
    fullRate loc baseRate first a U z = baseRate z := by
  simp [fullRate,firstExtra,ordinaryExtra,excess,cont]

theorem fullRate_bound (z : X) (fresh : (loc z).continued = false)
    (k : Fin 3) (q m : ℕ) (date : N → ℕ) (d : ℕ) (hd : d ≤ q)
    (eq : baseRate z = max 0 (basic k q m date (loc z) (guarded z) d))
    (P y : ℚ) (incoming : ordinaryExtra loc a U z ≤ y / Retained.Prefix.scale (loc z))
    (cap : initialCost k q m date (loc z) (guarded z) + first (guarded z) (loc z).start + y ≤ P) :
    fullRate loc baseRate first a U z ≤ (P - d) / Retained.Prefix.scale (loc z) := by
  rw [fullRate,eq,firstExtra,if_neg (by simp [fresh])]
  exact basic_limit k q m date (loc z) (guarded z) d hd le_rfl incoming cap

#print axioms fullRate_bound
#print axioms fullRate_continued
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
