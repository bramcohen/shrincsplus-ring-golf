import Uniform2754HighSourceOrderedEventOrdEarlyBitLinks
import Uniform2754HighSourceOrderedEventOrdEarlyNamed
import Uniform2754HighSourceOrderedEventOrdEarlyPriceRows
import Uniform2754HighSourceOrderedEventOrdEarlyRefs

/-! Each locally matched occurrence table charges its row. This check
is independent of the actual numerical upper bound on the edge. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Blocks
open Finset RunChain ForestMass ForestJoint
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {path : ℕ → Site} {bit b : ℕ → Bool} (hp : ∀ t, path (t+1) = step (path t) (bit t))
  (hh : high bit = high b) (hb : ∀ i, 7 ≤ i → i ≤ 12 → bit i = b i)
  {xs : List _root_.Uniform2754.EarlyReplay.Label} {E : Field}
local notation "Q" => fullRoots path bit
local notation "W" => window path bit
local notation "L" => Arm.ordered path bit

include hb in
theorem flag_link (B : Blocks Q) (w : B.Witness) (ha : w.1 ⊆ W)
    {t : ℕ} {x : Site} {j : Option ℕ} {s : Table.Scope} (hs : Skeleton.inScope s j)
    (hf : Skeleton.flagAt b xs t (pos path t x).val j) :
    Gate.matchesBit s (B.code (B.decodeAll path xs) w) j (decide ((t,x) ∈ w.1)) := by
  refine ⟨in_scope hs,?_⟩
  cases j with
  | none =>
    have hn : (t,x) ∉ w.1 := by
      intro h
      have hm := (mem_window path bit t x).mp (ha h)
      have he : Skeleton.root bit t = Skeleton.root b t := by
        rw [Skeleton.root,Skeleton.root,hb (t-1) (by omega) (by omega)]
      have hx := (marked_val bit t (pos path t x)).mpr hm
      rw [Skeleton.flagAt] at hf
      unfold Skeleton.marked at hx hf
      rw [he] at hx
      rw [hx] at hf
      contradiction
    simp [Gate.get,hn]
  | some j =>
    cases hj : xs[j]? with
    | none => simp [Skeleton.flagAt,hj] at hf
    | some a =>
      cases a <;> simp [Skeleton.flagAt,hj] at hf
      obtain ⟨rfl,rfl⟩ := hf
      exact B.read_flag path w hj

include hp hh hb in
theorem row_link (B : Blocks Q) (w : B.Witness) (ha : w.1 ⊆ W)
    (hz : w.2.1 ∈ Arm.routes L) (hc : (Arm.outcome Q E w.1 L w.2.1).cost ≠ 0)
    (hn : Skeleton.check b xs) (a : Ref) (i : Row.Input) (k : ℕ)
    (hl : Skeleton.linked b xs ⟨a.arm,a.path,a.t+1,(pos path (a.t+1) a.child).val⟩ i.node)
    (he : E a.t a.child * k ≤ (i.cap : ℝ)) :
    Row.Covers E w.1 k (B.code (B.decodeAll path xs) w) (a.read w.2.1) i := by
  have hm (p : List Bool) (h : Arm.readBit w.2.1 a.arm p) :=
    node_label hp hh hb hn a.arm p (Arm.read_kept ha hz hc a.arm p h)
  simp only [Skeleton.linked,Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs,hu⟩,hleft⟩,hright⟩,hf⟩,hy⟩,hl⟩,hr⟩,ht⟩ := hl
  refine ⟨B.valid_scope path w hs,B.node_link path w hu hy (hm _),
    B.node_link path w hleft hl (hm _),B.node_link path w hright hr (hm _),?_,?_,he⟩
  · by_cases h : i.node.terminal = true
    · exact Or.inl h
    rw [if_neg h] at ht
    exact Or.inr (flag_link hb B w ha hf ht)
  intro h
  rw [if_pos h] at ht
  exact Option.isNone_iff_eq_none.mp ht

#print axioms row_link
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Blocks
