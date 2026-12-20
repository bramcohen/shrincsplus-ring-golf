import Uniform2754IncompleteTerminalOwner
import Alias29PinCounts
import Uniform2754IncompleteSeedForm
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
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
open _root_.Uniform2754.IncompleteSeedForm (rho)

def repairPrice (m : ℕ) : ℚ≥0 := ((rho m).toNat : ℚ≥0)

theorem endCountEq (m : ℕ) : endCount m = (rho m).toNat := by
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
  | m+7 =>
    rw [endCount,if_neg (by omega : ¬ m+7 ≤ 4),if_neg (by omega : m+7 ≠ 5),
      if_neg (by omega : m+7 ≠ 6)]
    rfl

def repairMenu (j m : ℕ) := (lastRoutes (44-j) m).toFinset

theorem repairCount {j : ℕ} (lo : 36 ≤ j) (hi : j < 44) (m : ℕ) :
    ((repairMenu j m).card : ℚ≥0) ≤ repairPrice m := by
  have le := (List.toFinset_card_le (lastRoutes (44-j) m)).trans
    (countBound (by omega) (by omega) m)
  rw [endCountEq] at le
  exact Nat.cast_le.mpr le

theorem menuRepair {j : ℕ} {xs : List (Mark (Fin n))} (h : repair k r b j xs) :
    xs.map forget ∈ repairMenu j xs.length :=
  List.mem_toFinset.mpr (lastList h)

theorem repairPositive {j : ℕ} {xs : List (Mark (Fin n))} (lo : 36 ≤ j) (hi : j < 44)
    (h : repair k r b j xs) : 1 ≤ xs.length := by
  have a := card_pos.mpr ⟨_,menuRepair h⟩
  have l := (List.toFinset_card_le (lastRoutes (44-j) xs.length)).trans
    (countBound (by omega) (by omega) xs.length)
  have q := lt_of_lt_of_le a l
  by_contra! bad
  rw [show xs.length=0 by omega] at q
  exact (by decide : ¬ 0 < endCount 0) q

#print axioms repairCount
#print axioms repairPositive
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
