import Uniform2754IncompleteWaveContract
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
open _root_.Uniform2754.IncompleteBlockFold
open _root_.Uniform2754.BlockFold (Vec)

def groupStep (D : _root_.Uniform2754.IncompleteBlockFold.Block) (g : Group) (T : Vec Cut ℚ≥0) (s : Cut) : ℚ≥0 :=
  ∑ a ∈ range (D.cap + 1), ∑ good : Bool, ∑ m ∈ range 16,
    ((g.mons good m a).map fun v =>
      ∑ x ∈ range (D.cap + 1), ∑ y ∈ range (D.cap + 1),
        if v.j + a ≤ D.cap ∧ v.l ≤ min g.hi (D.cap - a) ∧ s.k ≤ a ∧ x + y + v.j + a ≤ D.cap
            ∧ _root_.Uniform2754.IncompleteBlockFold.target D s.k a v x y 0 = s then
          (∑ i ∈ range (a + 1), D.word good m s.k (a - s.k) i *
            withReturns D g T a v.l i x y) * v.w
        else 0).sum

theorem groupStepLe (D : _root_.Uniform2754.IncompleteBlockFold.Block) (g : Group) (T : Vec Cut ℚ≥0) (s : Cut) :
    groupStep D g T s ≤ groupValue D g T s := by
  unfold groupStep groupValue
  refine sum_le_sum fun a _ => sum_le_sum fun good _ => sum_le_sum fun m _ => ?_
  refine List.sum_le_sum fun v _ => ?_
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_range.mpr (Nat.zero_lt_succ D.cap)))
  simp only [Nat.add_zero]
  split
  · exact mul_le_mul' (sum_le_sum fun i _ => mul_le_mul' le_rfl
      (withReturnsLe D g T a v.l i x y)) le_rfl
  exact le_rfl

def stepBlock (D : _root_.Uniform2754.IncompleteBlockFold.Block) (T : Vec Cut ℚ≥0) (s : Cut) :=
  (D.groups.map fun g => groupStep D g T s).sum

theorem stepBlockLe (D : _root_.Uniform2754.IncompleteBlockFold.Block) (T : Vec Cut ℚ≥0) (s : Cut) :
    stepBlock D T s ≤ kernel D T s := by
  unfold stepBlock kernel
  exact List.sum_le_sum fun g _ => groupStepLe D g T s

#print axioms stepBlockLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
