import Uniform2754HighSourceOrderedEventOrdEarlyInject
import Uniform2754HighSourceOrderedEventOrdEarlyDecode

/-! Missing occurrence wires are safe on nonzero routes: if a bit
is on, its address must have been retained. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass ForestJoint Choice Shape
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

namespace Arm
variable {R : ℕ → Slice} {E : Field} {A W : Finset Pin} {l : List Arm} {zs : List Shape}

theorem read_kept (ha : A ⊆ W) (hz : zs ∈ routes l)
    (hc : (outcome R E A l zs).cost ≠ 0)
    (i : ℕ) (p : List Bool) (h : readBit zs i p = true) : kept R W l i p := by
  induction l generalizing zs i with
  | nil =>
    have he : zs = [] := by simpa [routes] using hz
    simp [readBit,he,Shape.active] at h
  | cons a l ih =>
    obtain ⟨⟨z,ys⟩,hm,rfl⟩ := mem_map.mp hz
    obtain ⟨ht,hy⟩ := mem_product.mp hm
    change (visit R E A z a.departure a.parent a.child).cost *
      (outcome R E A l ys).cost ≠ 0 at hc
    obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hc
    cases i with
    | zero => exact active_address ha ht hu p h
    | succ i => exact ih hy hv i h

end Arm
namespace Blocks

variable {R : ℕ → Slice} (B : Blocks R) (path : ℕ → Site)
  {xs : List _root_.Uniform2754.EarlyReplay.Label}

theorem read_node (w : B.Witness) {i j : ℕ} {p : List Bool}
    (h : xs[j]? = some (.node i p)) :
    Gate.get (B.code (B.decodeAll path xs) w) (some j) = Arm.readBit w.2.1 i p := by
  simp only [Gate.get,bit,code,decodeAll,h,Option.bind_some,decode,encode]
  cases Arm.readBit w.2.1 i p <;> rfl

theorem read_flag (w : B.Witness) {t j : ℕ} {x : Site}
    (h : xs[j]? = some (.flag t (pos path t x).val)) :
    Gate.get (B.code (B.decodeAll path xs) w) (some j) = decide ((t,x) ∈ w.1) := by
  have hj : B.decodeAll path xs j = some (.flag (t,x)) := by
    rw [decodeAll,h]; exact B.decode_flag path t x
  simp only [Gate.get,bit,code,hj,encode]
  cases decide ((t,x) ∈ w.1) <;> rfl

#print axioms Arm.read_kept
#print axioms read_node
#print axioms read_flag
end Blocks
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
