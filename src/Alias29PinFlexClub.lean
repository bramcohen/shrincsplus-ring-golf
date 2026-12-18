import Alias29PinFlexDelay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 12000
structure Club {X : Type} (p : X → Path) (w : Path) (S : Finset X) (i j : ℕ) (M : ℚ) : Prop where
  first : i < 36
  width : j ≤ 8
  low : 0 ≤ M
  hit : ∀ v ∈ S, ∃ x, 0 ≤ x ∧ x ≤ size j/2 ∧
    (frame w i).atSite j ((p v).site (i+1+j)) (1024+x)
  one : ∀ U ⊆ S, (∀ v ∈ U, ∀ a ∈ U, (p v).site (i+1+j)=(p a).site (i+1+j)) →
    Sparse p blank U (i+1+j) M
variable {X : Type} {p : X → Path} {w : Path} {S T : Finset X} {i j t : ℕ} {M : ℚ}
def reused (i j : ℕ) (M : ℚ) := M*(2^j/(2:ℚ)^lag i)
variable (h : Club p w S i j M)
include h
theorem Club.lowFee : 0 ≤ reused i j M := mul_nonneg h.low (by positivity)
theorem Club.mark {v : X} (hv : v ∈ S) : ∃ x,markAt (p v) w i j x ∧ x < size j := by
  obtain ⟨x,l,b,e⟩ := h.hit v hv
  have := size_pos j
  exact ⟨x,⟨l,by omega,e⟩,by omega⟩
theorem Club.returnSite {y : Site} (sub : T ⊆ S) (endAt : ∀ a ∈ T,(p a).site t=y)
    (early : t≤44) (late : i+1+lag i ≤ t) : Sparse p blank T t (reused i j M) := by
  have := h.first
  have := h.width
  unfold lag at late
  exact outerPrice (j:=j) (lag:=lag i) (by omega) early h.hit h.one sub endAt
    (by unfold lag;omega) (by unfold lag;omega)
theorem Club.run {r : Run} (v : r.valid8) (e : r.toll=1) :
    ((pool p w S r).card:ℚ) ≤ bits8 r * reused i j M := by
  rcases (pool p w S r).eq_empty_or_nonempty with empty|⟨a,ha⟩
  · rw [empty,card_empty,Nat.cast_zero]
    exact mul_nonneg (by unfold bits8;positivity) h.lowFee
  obtain ⟨mem,models⟩ := mem_filter.mp ha
  obtain ⟨_,m,sm⟩ := h.mark mem
  have late := afterRun h.first h.width m sm models e
  have d : r ≠ .dark := by rintro rfl; contradiction
  obtain ⟨_,l,k⟩ := Run.span8 v d
  have k1 := h.returnSite (T:=pool p w S r) (filter_subset _ _)
    (fun _ hx => prescribedSite8 (w:=w) (mem_filter.mp hx).2 e) (by omega) late
  rw [bits8,mul_comm,←mul_div_assoc,mul_one]
  exact longPrice v d k1 (Subset.refl _) (w:=w) (fun _ hx => (mem_filter.mp hx).2)
#print axioms Club.run
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
