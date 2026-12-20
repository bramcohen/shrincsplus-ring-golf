import Uniform2754HighSourceOrderedEventOrdEarlyRead
import Uniform2754HighSourceOrderedEventOrdEarlyFrames

/-! Translate the binary scope and node-index checks into equalities
on values read from an encoded witness. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Blocks
open Finset RunChain ForestMass
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {R : ℕ → Slice} (B : Blocks R) (path : ℕ → Site)
  {xs : List _root_.Uniform2754.EarlyReplay.Label} {s : Table.Scope}
  {i : ℕ} {p : List Bool} {j : Option ℕ}

theorem valid_scope (w : B.Witness) (h : Skeleton.validScope xs s) :
    Table.admissible (B.code (B.decodeAll path xs) w) s := by
  intro j hj
  have hs := List.all_eq_true.mp h (j,false) hj
  have hd (x : Bool) : digit x ≠ Digit.high := by cases x <;> simp [digit]
  unfold code decodeAll
  cases he : xs[j]? with
  | none => simp [encode]
  | some a =>
    cases a <;> simp [Skeleton.validScope.scheduleBit,he,decode,encode,hd] at hs ⊢

theorem in_scope (h : Skeleton.inScope s j) : ∀ k, j = some k → (k,false) ∈ s := by
  intro k hk
  subst j
  simpa [Skeleton.inScope] using h

theorem node_link (w : B.Witness)
    (hs : Skeleton.inScope s j) (hn : Skeleton.nodeAt xs i p j)
    (hm : Arm.readBit w.2.1 i p → _root_.Uniform2754.EarlyReplay.Label.node i p ∈ xs) :
    Gate.matchesBit s (B.code (B.decodeAll path xs) w) j (Arm.readBit w.2.1 i p) := by
  refine ⟨in_scope hs,?_⟩
  cases j with
  | none =>
    have he : (i,p) ∉ Skeleton.nodes xs := by simpa [Skeleton.nodeAt] using hn
    have hf : Arm.readBit w.2.1 i p = false := by
      by_contra h
      exact he (List.mem_filterMap.mpr ⟨_,hm (by simpa using h),rfl⟩)
    exact hf.symm
  | some k =>
    cases hk : xs[k]? with
    | none => simp [Skeleton.nodeAt,hk] at hn
    | some a =>
      cases a <;> simp [Skeleton.nodeAt,hk] at hn
      obtain ⟨rfl,rfl⟩ := hn
      exact B.read_node path w hk

#print axioms valid_scope
#print axioms node_link
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Blocks
