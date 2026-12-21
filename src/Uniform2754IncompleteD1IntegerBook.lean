import Uniform2754IncompleteD1IntegerForward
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

structure IntegerBook (k : Fin 3) (j : Fin 44) where
  run : ∀ a ∈ 28::plan j k, IntegerForward rankPrice ⟨Event.width k,a,j.val⟩
  cap : ℕ × ℕ → ℕ → ℕ
  terminal : ∀ z : ℕ × ℕ, ∀ a, ∀ ha : a ∈ 28::plan j k, z.1 ≤ a →
    (run a ha).charge z ≤ cap z a

namespace IntegerBook
variable {k : Fin 3} {j : Fin 44} (B : IntegerBook k j)

def price (z : ℕ × ℕ) (a : ℕ) := (B.cap z a : ℚ) / 2^256

theorem checked (z : ℕ × ℕ) (a : ℕ) (ha : a ∈ 28::plan j k) (le : z.1 ≤ a) :
    anchorCost rankPrice ⟨Event.width k,a,j.val⟩ z ≤ B.price z a :=
  ((B.run a ha).bound z).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (B.terminal z a ha le)) (by positivity))

def momentWord (i : Fin 28) (A : ℚ≥0) (a : ℕ) (cost : ℕ × ℕ → ℕ) (w : ℕ)
    (scale : ℚ) (pos : 0 < scale)
    (room : (1 + ∑ z ∈ classes (i.val+1), cost z) * 9^(i.val+1) < 2^w)
    (round : ∀ z ∈ classes (i.val+1),
      selectedPrice (Event.width k) z.1 (i.val+1) (plan j k) (B.price z) * scale ≤ cost z)
    (fields : ∀ d ≤ i.val+1, (d.factorial : ℚ) * digit w d
      (profileSum (classes (i.val+1)) cost (classRates (i.val+1)) w) *
        rateScale k j ^ d * (A : ℚ) ≤ (digit 352 (i.val+1-d) a : ℚ) * scale) :
    MomentFields i j k A a :=
  ⟨B.price,cost,w,scale,pos,room,fun z _ => B.checked z,round,fields⟩

#print axioms momentWord
end IntegerBook
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
