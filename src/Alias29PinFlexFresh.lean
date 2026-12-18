import Alias29PinFlexPaired
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

variable [DecidableEq X] {i j t : ℕ} {M : ℚ} {A B V : Finset X} {y : Site}
def laterSite (a w : Path) (i t : ℕ) :=
  (i < t ∧ AliasSite (a.site t) (w.site t)) ∨
    (∃ k r x,i<k ∧ t=k+1+r ∧ x < size r ∧ markAt a w k r x) ∨
    (t=44 ∧ i+1+10 ≤ 44)
theorem delay {a : Path} {x : ℤ} (m : markAt a w i j x) (u : x < size j)
    (b : j ≤ 8) (r : laterSite a w i t) :
    i+1+9 ≤ t ∧ (t=i+1+9 → x=0) := by
  rcases r with ⟨l,e⟩|⟨k,d,y,l,rfl,h,e⟩|⟨rfl,h⟩
  · rw [show t=i+1+(t-(i+1)) by omega] at e
    have := (returnAlias m b e).resolve_left (fun h => u.ne h.2)
    exact ⟨by omega,fun _ => this.2 (by omega)⟩
  · rw [show k=i+1+(k-(i+1)) by omega] at e
    have := laterOuter m b u e h
    exact ⟨by omega,fun _ => this.2 (by omega)⟩
  exact ⟨by omega,by omega⟩
theorem freshPair (e : Club p w A i (j-1) M) (m : Club p w B i j M)
    (l : 2 ≤ j) (stop : t ≤ 44) (av : V ⊆ A ∪ B)
    (dest : ∀ a ∈ V,(p a).site t=y) (ret : ∀ a ∈ V,laterSite (p a) w i t)
    (u : ∀ a ∈ V ∩ A,∃ x,markAt (p a) w i (j-1) x ∧ 0 ≤ x ∧ x < (0:ℤ)+(edgeSpan j:ℤ))
    (v : ∀ a ∈ V ∩ B,∃ x,markAt (p a) w i j x ∧ 1 ≤ x ∧ x < (1:ℤ)+(innerSpan j:ℤ)) :
    Sparse p blank V t (M*twoFee j (t-(i+1))) := by
  by_cases age : i+1+10 ≤ t
  · exact paired e m l age stop av dest u v
  have edge : V ⊆ A := by
    intro a ha
    refine (mem_union.mp (av ha)).resolve_right ?_
    intro h
    obtain ⟨x,r,z,b⟩ := v a (mem_inter.mpr ⟨ha,h⟩)
    have sx : x < size j := by
      have r1 := m.width
      have r2 : innerSpan j < size j := by
        interval_cases j <;> decide
      omega
    obtain ⟨g,k⟩ := delay r sx m.width (ret a ha)
    have := k (by omega)
    omega
  rcases V.eq_empty_or_nonempty with z|⟨a,ha⟩
  · intro R sr _
    have k : R=∅ := eq_empty_of_forall_notMem (fun x hx => by have := sr hx;simp [z] at this)
    rw [k,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg e.low (by unfold twoFee;split <;> positivity)
  obtain ⟨x,r,h⟩ := e.mark (edge ha)
  have d := (delay r h e.width (ret a ha)).1
  refine sparseMono p (e.returnSite edge dest stop (by unfold lag;omega)) (Subset.refl _) ?_
  rw [reused,twoFee,if_neg (by omega : ¬12 ≤ t-(i+1)),lag,min_eq_left (by omega : 9 ≤ 44-(i+1))]
  apply mul_le_mul_of_nonneg_left _ e.low
  have a1 : (2:ℚ)^j=2^(j-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  rw [a1]
  linarith [show (0:ℚ) ≤ 2^(j-1) by positivity]
#print axioms freshPair

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
