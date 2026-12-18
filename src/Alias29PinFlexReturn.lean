import Alias29PinFlexWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

variable {u i j k r J n : ℕ} {key : X → Fin u} {U V : Finset X} {M : ℚ}
theorem Club.cross (h : Club p w U i j M) (order : i < k) (hi : k < 36)
    (small : r ≤ 8) (sub : V ⊆ U) (group : ∀ a ∈ V,inGroup (p a) w k J r n) :
    Club p w V k r (reused i j M) := by
  refine ⟨hi,small,h.lowFee,fun a ha => (group a ha).hit,?_⟩
  intro T st eq
  rcases T.eq_empty_or_nonempty with z|⟨a,ha⟩
  · intro R sr _
    have e : R=∅ := eq_empty_of_forall_notMem (fun x hx => by have := sr hx; simp [z] at this)
    rw [e,card_empty,Nat.cast_zero,zero_mul];exact h.lowFee
  obtain ⟨_,m,sm⟩ := h.mark (sub (st ha))
  obtain ⟨x,l,t,e⟩ := (group a (st ha)).hit
  have pos := size_pos r
  have v : markAt (p a) w (i+1+(k-(i+1))) r x := by
    rw [Nat.add_sub_of_le order]
    exact ⟨l,by omega,e⟩
  have late := (laterOuter m h.width sm v (by omega)).1
  exact h.returnSite (st.trans sub) (y:=(p a).site (k+1+r))
    (fun x hx => eq x hx a ha) (by omega) (by unfold lag;omega)
theorem Club.sleep (h : Club p w U i j M) (lo : 28 ≤ i) (hi : i < 32)
    (sub : V ⊆ U) {a : X} (ha : a ∈ V) : Models (p a) w 32 .dark := by
  obtain ⟨_,m,sm⟩ := h.mark (sub ha)
  refine ⟨trivial,?_⟩
  intro d hd
  exact afterSilent m h.width sm (by omega : i < 32+d) (by omega)
theorem Club.restrict (h : Club p w U i j M) (sub : V ⊆ U) : Club p w V i j M :=
  ⟨h.first,h.width,h.low,fun a ha => h.hit a (sub ha),fun _ s => h.one _ (s.trans sub)⟩
#print axioms Club.cross
#print axioms Club.sleep

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
