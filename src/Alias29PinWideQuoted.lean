import Alias29PinWideOffer
import Alias29PinWideSixteen
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {q z u : ℕ} {key : X → Fin u} {M N : H → ℚ} {V : H → Finset X}
  {r : H → Run} {m : H → Bool} {T : ℕ → ℕ → ℚ}
def plainAfter (g : H → Status) (b : ℕ) (r : H → Run) (m : H → Bool) :=
  fun j => (g j).after b (.plain (r j)) (m j)
def funds (u q z : ℕ) (T : ℕ → ℕ → ℚ) (v : H → Status) (r : H → Run)
    (P : Row H 8 → ℚ) :=
  ∀ x,∀ A : Finset (H → Option Ticket),
    (∀ o ∈ A, approved 32 q z (deficient r 8 x) r o) →
    ∑ o ∈ A,billable v u o T ≤ P x
theorem funded [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (S j) 8 (M j) (g j))
    (sub : ∀ j,V j ⊆ S j) (ne : ∀ j,(V j).Nonempty)
    (model : ∀ j,∀ x ∈ V j,Models (p x) w 32 (r j))
    (next : ∀ j,Paired.History p key w (V j) 9 (N j) (plainAfter g 8 r m j))
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h)
    {P : Row H 8 → ℚ} (price : funds u q z T (plainAfter g 8 r m) r P) :
    (∑ a ∈ Fintype.piFinset V,portion (p ∘ a) w 8 q z * finalValue w (p ∘ a)) ≤
      (∏ j,N j)*avg P := by
  simp only [portion,←avgRight,←sumAvg8,←avgTimes]
  apply avgMono
  intro x
  obtain ⟨A,l,e⟩ := auction (p:=p) (w:=w) V model x q z
  have nz (j) := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (next j))
  refine e.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (price x A l) (prod_nonneg fun j _ => nz j)))
  rw [mul_sum]
  exact sum_le_sum fun o ho => reservedCost hu hw old sub ne (m:=m) (r:=fun j => .plain (r j))
    (fun j y hy => ⟨model j y hy,trivial⟩) next o (l o ho).2 T cap
#print axioms funded
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
