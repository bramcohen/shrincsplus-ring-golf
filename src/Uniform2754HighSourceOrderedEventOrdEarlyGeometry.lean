import Uniform2754HighSourceOrderedEventOrdEarlyActivity
import Uniform2754HighSourceOrderedEventOrdForestCoord

/-! Geometry up to the independent-start cut. Binary prefixes have
distinct children through depth eleven. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass ForestJoint
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

variable {path : ℕ → Site} {bit : ℕ → Bool}
  (hp : ∀ t, path (t+1) = step (path t) (bit t)) (h0 : path 0 = 0)

def layer (path : ℕ → Site) (t : ℕ) : Slice :=
  univ.filter fun x => x.val < 2^t ∧ x ≠ path t

theorem layer_mem {t : ℕ} {x : Site} :
    x ∈ layer path t ↔ x.val < 2^t ∧ x ≠ path t := by simp [layer]

theorem step_small {t : ℕ} (ht : t < 11) {x : Site} (hx : x.val < 2^t) (b : Bool) :
    (step x b).val = 2*x.val + b.toNat := by
  have h : 2^t ≤ 1024 := Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ 10 by omega)
  unfold step
  exact Nat.mod_eq_of_lt (by cases b <;> simp <;> omega)

theorem step_bound {t : ℕ} (ht : t < 11) {x : Site} (hx : x.val < 2^t) (b : Bool) :
    (step x b).val < 2^(t+1) := by
  rw [step_small ht hx, pow_succ]
  cases b <;> simp <;> omega

theorem parent_eq {t : ℕ} (ht : t < 11) {x y : Site}
    (hx : x.val < 2^t) (hy : y.val < 2^t) {b d : Bool}
    (he : step x b = step y d) : x = y := by
  have h := congrArg Fin.val he
  rw [step_small ht hx, step_small ht hy] at h
  apply Fin.ext
  cases b <;> cases d <;> simp at h <;> omega

include hp h0 in
theorem path_lt (t : ℕ) (ht : t ≤ 11) : (path t).val < 2^t := by
  induction t with
  | zero => simp [h0]
  | succ t ih =>
    rw [hp]
    exact step_bound ht (ih (by omega)) _

include hp h0 in
theorem root_layer (t : ℕ) (ht : t ≤ 11) :
    fullRoots path bit t ⊆ layer path t := by
  cases t with
  | zero => simp [fullRoots]
  | succ t =>
    have hl := path_lt hp h0 t (by omega)
    rw [fullRoots, if_pos (by omega), Nat.add_sub_cancel, singleton_subset_iff, layer_mem, rt, hp]
    refine ⟨step_bound ht hl _, ?_⟩
    cases bit t
    · exact (distinct _).symm
    · exact distinct _

theorem layer_disjoint (path : ℕ → Site) (t : ℕ) (ht : t < 11) :
    (↑(layer path t) : Set Site).PairwiseDisjoint fun x => kids {x} := by
  intro x hx y hy hne
  apply disjoint_left.mpr
  intro c hc hd
  change c ∈ kids {x} at hc
  change c ∈ kids {y} at hd
  rw [two_kids] at hc hd
  simp only [mem_insert, mem_singleton] at hc hd
  rcases hc with rfl | rfl <;> rcases hd with h | h <;>
    exact hne (parent_eq ht (layer_mem.mp hx).1 (layer_mem.mp hy).1 h)

include hp h0 in
theorem layer_children (t : ℕ) (ht : t < 11) :
    (layer path t).biUnion (fun x => kids {x}) ⊆ layer path (t+1) \ fullRoots path bit (t+1) := by
  intro y hy
  rw [mem_biUnion] at hy
  obtain ⟨x,hx,hxy⟩ := hy
  change y ∈ kids {x} at hxy
  obtain ⟨hl,hne⟩ := layer_mem.mp hx
  have hdiff (b d : Bool) : step x b ≠ step (path t) d :=
    fun h => hne (parent_eq ht hl (path_lt hp h0 t (by omega)) h)
  rw [two_kids] at hxy
  simp only [mem_insert, mem_singleton] at hxy
  rw [mem_sdiff, layer_mem, fullRoots, if_pos (by omega), mem_singleton, rt,
    Nat.add_sub_cancel, hp]
  rcases hxy with rfl | rfl <;> exact ⟨⟨step_bound ht hl _, hdiff _ _⟩, hdiff _ _⟩

include hp h0 in
theorem first_two : (path 8).val / 64 = 2 * (bit 0).toNat + (bit 1).toNat := by
  have he (t : ℕ) (h : t < 8) : (path (t+1)).val / 2 = (path t).val := by
    rw [hp, step_small (by omega : t < 11) (path_lt hp h0 t (by omega))]
    cases bit t <;> simp
    omega
  have hb : (path 2).val = 2 * (bit 0).toNat + (bit 1).toNat := by
    rw [hp 1, step_small (by decide : 1 < 11) (path_lt hp h0 1 (by decide))]
    rw [hp 0, step_small (by decide : 0 < 11) (path_lt hp h0 0 (by decide)),h0]
    simp
  have h2 := he 2 (by decide)
  have h3 := he 3 (by decide)
  have h4 := he 4 (by decide)
  have h5 := he 5 (by decide)
  have h6 := he 6 (by decide)
  have h7 := he 7 (by decide)
  norm_num at h2 h3 h4 h5 h6 h7
  omega

#print axioms layer_children
#print axioms first_two
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
