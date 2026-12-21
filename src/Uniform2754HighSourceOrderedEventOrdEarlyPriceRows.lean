import Uniform2754HighSourceOrderedEventOrdEarlyGate
import Uniform2754HighSourceOrderedEventOrdEarlyFactors
import Uniform2754HighSourceOrderedEventOrdEarlyForest

/-! Multiply the _root_.Uniform2754.EarlyReplay.normalized price tables for all occurrences. Only
local coordinate matches and the edge upper bounds are needed here. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass ForestJoint
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Row

structure Input where
  node : Gate.Node
  cap : ℕ

def Input.factor (k : ℕ) (i : Input) := Gate.table k i.cap i.node

structure Covers (E : Field) (A : Finset Pin) (k : ℕ) (u : Env) (a : Row) (i : Input) : Prop where
  dom : Table.admissible u i.node.scope
  used : Gate.matchesBit i.node.scope u (some i.node.used) a.used
  left : Gate.matchesBit i.node.scope u i.node.left a.left
  right : Gate.matchesBit i.node.scope u i.node.right a.right
  flag : i.node.terminal = true ∨ Gate.matchesBit i.node.scope u i.node.flag (decide (a.pin ∈ A))
  omitted : i.node.terminal = true → i.node.flag = none
  cap : E a.t a.child * (k : ℝ) ≤ i.cap

variable {R : ℕ → Slice} {E : Field} {A W : Finset Pin} {u : Env} {k : ℕ}

theorem cover_bound {a : Row} {i : Input} (hk : 0 < k)
    (ho : a.ok R A) (h : Covers E A k u a i) :
    a.price E ≤ (Table.read u (i.factor k) : ℝ) / k := by
  have he : Table.read u (i.factor k) = if a.used then i.cap else k := by
    rcases h.flag with ht | hf
    · exact Gate.evaluate _ _ _ _ h.dom h.used h.left h.right
        (show Gate.matchesBit i.node.scope u i.node.flag false by
          rw [h.omitted ht]; simp [Gate.matchesBit,Gate.get]) (Or.inl ht)
    exact Gate.evaluate _ _ _ _ h.dom h.used h.left h.right hf
      (Or.inr (by simpa using ho.1))
  rw [he,le_div_iff₀ (by positivity)]
  unfold price
  split
  · exact h.cap
  · simp

theorem list_bound {xs : List Row} {is : List Input} (hk : 0 < k)
    (hn : ∀ t x, 0 ≤ E t x) (ho : ∀ a ∈ xs, a.ok R A)
    (h : List.Forall₂ (Covers E A k u) xs is) :
    (xs.map (price E)).prod ≤ _root_.Uniform2754.EarlyReplay.normalized k u (is.map (Input.factor k)) := by
  induction h with
  | nil => simp [_root_.Uniform2754.EarlyReplay.normalized]
  | @cons a i xs is ha _ ih =>
    have hp : 0 ≤ price E a := by unfold price; split <;> [exact hn _ _; exact zero_le_one]
    have hb := cover_bound hk (ho a (List.mem_cons_self ..)) ha
    have ht := ih (fun y hy => ho y (List.mem_cons_of_mem _ hy))
    unfold _root_.Uniform2754.EarlyReplay.normalized at ht ⊢
    simp only [List.map_cons,List.prod_cons]
    exact mul_le_mul_of_nonneg_left ht hp |>.trans
      (mul_le_mul_of_nonneg_right hb (List.prod_nonneg (by simp; intros; positivity)))

theorem score_bound {l : List Arm} {zs : List Shape} {is : List Input}
    (hk : 0 < k) (hn : ∀ t x, 0 ≤ E t x)
    (ha : A ⊆ W) (hz : zs ∈ Arm.routes l) (hc : Choice.score A (Arm.outcome R E A l zs) ≠ 0)
    (h : List.Forall₂ (Covers E A k u) (Arm.forest R W l zs) is) :
    Choice.score A (Arm.outcome R E A l zs) ≤
      _root_.Uniform2754.EarlyReplay.normalized k u (is.map (Input.factor k)) := by
  obtain ⟨ho,he,_⟩ := Arm.forest_score ha hz hc
  rw [← he]
  exact list_bound hk hn ho h

#print axioms score_bound
end Row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
