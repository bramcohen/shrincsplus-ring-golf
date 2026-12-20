import Uniform2754IncompleteTerminalMenu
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
namespace Terminal
open _root_.Uniform2754.IncompleteWord (Law live liveMask_lt sendMask_lt)
open _root_.Uniform2754.IncompleteEndFold (freshLaw)
open Partial.EndWord (tableMask)

structure Outcomes (X : Type) where
  items : Finset X
  weight : X → ℚ≥0
  mask : X → ℕ
  stays : X → Bool
  small : ∀ x ∈ items, mask x < 16

def Outcomes.law {X : Type} (D : Outcomes X) : Law := fun M s =>
  ∑ x ∈ D.items, if D.mask x = M ∧ D.stays x = s then D.weight x else 0

theorem maskSmall {u : Run} (h : u.valid) {m : ℕ} (_hm : m < 16) : tableMask u m < 16 := by
  cases u with
  | dark => exact (by decide : 15 < 16)
  | initial _ => exact liveMask_lt _ _ _
  | joins _ _ => exact liveMask_lt _ _ _
  | visit i => change i < 4 at h; change 15 ^^^ 2^i < (16:ℕ); interval_cases i <;> decide +kernel
  | send i => exact sendMask_lt i h _

theorem starterValid {u : Run} (h : u ∈ starters) : u.valid := by
  obtain ⟨d,l,rfl⟩ := mem_image.mp h
  exact Nat.le_of_lt_succ (mem_range.mp l)

theorem incomingValid {u : Run} {paid : Bool} (h : u ∈ incomingSet paid) : u.valid := by
  rcases mem_union.mp h with e|e
  · split at e
    · exact starterValid e
    simp at e
  obtain ⟨i,l,m⟩ := mem_biUnion.mp e
  have hi := mem_range.mp l
  simp only [incomingAt,mem_insert,mem_image,mem_filter,mem_range] at m
  rcases m with rfl|rfl|⟨d,⟨hd,le⟩,rfl⟩
  · exact hi
  · exact hi
  exact ⟨le,Nat.le_of_lt_succ hd⟩

def outcomes (p pr : ℕ → ℚ≥0) (b : ℕ) (V : Finset Run) (h : ∀ u ∈ V, u.valid) :
    Outcomes (Run × ℕ) where
  items := V ×ˢ range 16
  weight z := pr (lagAt b z.1) * (p z.2 * 2⁻¹ ^ spent z.1)
  mask z := tableMask z.1 z.2
  stays z := survives z.1
  small _ hz := maskSmall (h _ (mem_product.mp hz).1) (mem_range.mp (mem_product.mp hz).2)

theorem outcomesEq (p pr : ℕ → ℚ≥0) (b : ℕ) (V : Finset Run) (h : ∀ u ∈ V, u.valid)
    (M : ℕ) (s : Bool) :
    (outcomes p pr b V h).law M s = ∑ u ∈ V, pr (lagAt b u) * runLaw p u M s := by
  simp only [Outcomes.law,outcomes,sum_product,runLaw,mul_sum,mul_ite,mul_zero]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sameIf

theorem newLaw (p pr : ℕ → ℚ≥0) (one : ∑ m ∈ range 16, p m = 1)
    (b : ℕ) (paid : Bool) :
    (outcomes p pr b (incomingSet paid) (fun _ => incomingValid)).law = freshLaw p pr b paid := by
  funext M s
  rw [outcomesEq,menuLaw p pr one]

theorem oldLaw (p : ℕ → ℚ≥0) :
    (outcomes p (fun _ => 1) 0 starters (fun _ => starterValid)).law = live p 0 := by
  funext M s
  simp only [outcomesEq,one_mul,startersSum]

#print axioms newLaw
#print axioms oldLaw
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
