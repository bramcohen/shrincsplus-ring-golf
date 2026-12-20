import Uniform2754HighSourceOrderedEventOrdEarlyPrefix
import Uniform2754HighSourceOrderedEventOrdEarlyGeometry

/-! Independent date-eight starts using only bits zero and one for
the displacement interval. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass ForestJoint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

def high (bit : ℕ → Bool) : ℕ := 2 * (bit 0).toNat + (bit 1).toNat

def starts8 (path : ℕ → Site) (bit : ℕ → Bool) : Slice :=
  univ.filter fun x =>
    x ≠ path 8 ∧ x ∉ fullRoots path bit 8 ∧
    ∃ j : ℤ, (-64 : ℤ) * (high bit : ℤ) - 63 ≤ j ∧
      j ≤ 255 - 64 * (high bit : ℤ) ∧ ForestMass.off path 8 x = (j : Forest.Off)

variable {path : ℕ → Site} {bit : ℕ → Bool}
  (hp : ∀ t, path (t+1) = step (path t) (bit t)) (h0 : path 0 = 0)
  {E : Field} {A : Finset Pin}
local notation "R" => fullRoots path bit

include hp h0 in
theorem starts8_cover :
    (layer path 7).biUnion (fun x => kids {x}) ⊆ starts8 path bit := by
  intro x hx
  obtain ⟨hm,hr⟩ := mem_sdiff.mp (layer_children hp h0 7 (by decide) hx)
  obtain ⟨hl,hne⟩ := layer_mem.mp hm
  have hh : (path 8).val / 64 = high bit := first_two hp h0
  refine mem_filter.mpr ⟨mem_univ _, hne, hr, (x.val : ℤ) - (path 8).val, ?_⟩
  change x.val < 256 at hl
  refine ⟨by omega, by omega, ?_⟩
  simp [ForestMass.off,zc]

include hp h0 in
theorem cut8 (he : ∀ t x, 0 ≤ E t x) (hup : ∀ t x, E t x ≤ 1)
    (ha : ∀ p ∈ A, 8 < p.1) :
    relaxed R E 46 A ≤
      ((∏ y ∈ starts8 path bit, start R E A 46 7 y) *
       ∏ j ∈ range 38, ∏ x ∈ R (8+j), launch R E A 46 (8+j) x).coeff A := by
  exact cut_bound (D:=layer path) he hup 7 38
    (fun t ht c hc => by have h : 8 < t+1 := ha _ hc; omega)
    (fun t ht => root_layer hp h0 t (by omega))
    (fun t ht => layer_disjoint path t (by omega))
    (fun t ht => layer_children hp h0 t (by omega))
    _ (starts8_cover hp h0)

#print axioms cut8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
