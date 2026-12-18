import Alias29PinFlexWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

def stretch (M : H → ℚ) (W : H → Bool → ℚ) := fun j e => M j * W j e
theorem weightScale (M : H → ℚ) (W : H → Bool → ℚ) (g : H → Status)
    {s : Finset H} (h : s ⊆ others g) :
    weight (stretch M W) g s = (∏ j,M j)*weight W g s := by
  have l : (∏ j,M j) = (∏ j ∈ centers g,M j)*((∏ j ∈ others g \ s,M j)*(∏ j ∈ s,M j)) := by
    rw [prod_sdiff h,centers,others,prod_filter_mul_prod_filter_not]
  simp only [weight,stretch,prod_mul_distrib]
  rw [l];ring
theorem amountScale (M : H → ℚ) (W : H → Bool → ℚ) (g : H → Status) (T : ℕ → ℕ → ℚ) :
    amount (stretch M W) g T = (∏ j,M j)*amount W g T := by
  rw [amount,amount,mul_sum]
  apply sum_congr rfl
  intro s hs
  rw [weightScale M W g (mem_powerset.mp hs),mul_assoc]
theorem darkOld {u b : ℕ} {key : X → Fin u} {U V : Finset X} {M N : ℚ} {v : Status}
    (old : Paired.History p key w U b M v) (sub : V ⊆ U) (ne : V.Nonempty)
    (dark : ∀ x ∈ V, Models (p x) w (4*b) .dark)
    (next : Paired.History p key w V (b+1) N v) : Paired.History p key w V b N v := by
  refine ⟨fun x hx => old.1 x (sub hx),?_⟩
  cases v with
  | pending => exact next.2
  | centered =>
    obtain ⟨x,hx⟩ := ne
    have e := (current w b (dark x hx)).1.mp ((old.1 x (sub hx)).mpr rfl)
    exact nomatch e
  | released a i r m =>
    obtain ⟨s,_,hi,ok,z,k⟩ := next.2
    exact ⟨s,old.2.2.1,hi,ok,z,k⟩
#print axioms amountScale
#print axioms darkOld

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
