import Uniform2754IncompleteD1UpperScale
import Uniform2754IncompleteD1ShortAnchor
import Uniform2754IncompleteD1MomentFields
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open Layout _root_.Uniform2754.D1.Fresh
open LateCount.Full.Alive LateCount.Full.Alive.Prefix LateCount.Full.Alive.Prefix.LoadFamily
open _root_.Uniform2754.SideEval.Wide (digit)
set_option exponentiation.threshold 4096

def upperTable (u q : ℕ) (cap : ℕ × ℕ → ℕ) (z : ℕ × ℕ) :=
  upperCost u q z.1 (cap z)

def upperMoment {i : Fin 28} {j : Fin 44} {k : Fin 3} {A : ℚ≥0} {a : ℕ}
    (empty : plan j k = []) (cap : ℕ × ℕ → ℕ)
    (checked : ∀ z ∈ classes (i.val+1),
      anchorCost rankPrice ⟨Event.width k,28,j.val⟩ z ≤ (cap z : ℚ) / 2^256)
    (w : ℕ)
    (room : (1 + ∑ z ∈ classes (i.val+1), upperTable (Event.width k) (i.val+1) cap z) *
      9^(i.val+1) < 2^w)
    (fields : ∀ d ≤ i.val+1, (d.factorial : ℚ) * digit w d
      (profileSum (classes (i.val+1)) (upperTable (Event.width k) (i.val+1) cap)
        (classRates (i.val+1)) w) * rateScale k j ^ d * (A : ℚ) ≤
        (digit 352 (i.val+1-d) a : ℚ) * upperScale (Event.width k) (i.val+1)) :
    MomentFields i j k A a where
  prices z _ := (cap z : ℚ) / 2^256
  cost := upperTable (Event.width k) (i.val+1) cap
  w := w
  scale := upperScale (Event.width k) (i.val+1)
  pos := Nat.cast_pos.mpr (upperScalePos (by fin_cases k <;> decide) _)
  room := room
  checked := by
    intro z hz b hb _
    rw [empty,List.mem_singleton] at hb
    subst b
    exact checked _ hz
  round := by
    intro z hz
    rw [empty]
    exact (upperExact (by fin_cases k <;> decide : 1 < Event.width k)
      (show i.val+1 ≤ 28 by omega) (classMem _ z |>.mp hz).1 (cap z)).le
  fields := fields

theorem shortPlan (k : Fin 3) : plan 1 k = [] := by fin_cases k <;> decide +kernel

theorem shortPrices (k : Fin 3) (z : ℕ × ℕ) :
    anchorCost rankPrice ⟨Event.width k,28,1⟩ z ≤ (shortCap (Event.width k) z : ℚ) / 2^256 :=
  shortChecked (by fin_cases k <;> decide) z

#print axioms upperMoment
#print axioms shortPlan
#print axioms shortPrices
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
