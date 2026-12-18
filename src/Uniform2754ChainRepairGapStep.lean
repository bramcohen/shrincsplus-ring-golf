import Uniform2754ChainRepairGapJoint
import Uniform2754ChainRepairGapPackage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {X H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {p : X → Path} {key : X → Fin u} {w : Path}
def Carries (p : X → Path) (key : X → Fin u) (w : Path) (b : ℕ)
    (f : (H → Path) → ℚ) (F : (H → Status) → ℚ) : Prop :=
  ∀ (S A : H → Finset X) (M : H → ℚ) (g : H → Status),
    (∀ j,Package p key w (S j) (A j) b (M j) (g j)) →
    (∑ x ∈ Fintype.piFinset S, f (p ∘ x)) ≤ (∏ j,M j)*F g

theorem carryStep [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u) (hb : b<11)
    (d m : Mask) (mark : Marks H) (ok : safe mark)
    {f : (H → Path) → ℚ} {F : (H → Status) → ℚ}
    (lo : ∀ a, 0≤f a) (hi : ∀ a, 0≤F a)
    (next : Carries p key w (b+1) f F) :
    Carries p key w b (fun a => avg (realWord w b m d f a))
      (fun g => jointSum g u b (flipWord w (4*b)) m mark (quoteWord b d F g mark) /
        (radix b:ℚ)^Fintype.card H) := by
  intro S A M g old
  have hp (j) (x) (hx : x∈S j) := (old j).width x ((old j).carry.1 hx)
  have h (j) := (old j).carry.exact
  simp only [avg,←sum_div,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have nz (j) := (Nat.cast_nonneg _).trans (totalHistory hu hw (h j))
  refine exactDuty hu hw hp hb h mark nz ok
    (fun x z => realWord w b m d f (p ∘ x) z) ?_ ?_ (quoteWord b d F g mark) ?_ ?_
  · intro x z
    rw [realWord];split
    · exact mul_nonneg (nonnegAvg _) (lo _)
    exact le_rfl
  · intro x z e
    exact Classical.byContradiction fun n => e (if_neg n)
  · intro r z;exact mul_nonneg (nonnegAvg _) (hi _)
  intro r T N sub ne model _ rate z
  let c := avg (fun t => Masks.ind (matchesMask b d r z t))
  have v := next T (fun j => extend p w (A j) b (r j)) N (afterwards b g mark r)
    (fun j => by rw [rate j];exact (old j).progress hu hw hb (sub j) (ne j) (model j) _ (ok r j))
  rw [quoteWord,mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v (nonnegAvg _))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have l (j : H) := model j (x j) (Fintype.mem_piFinset.mp hx j)
  rw [realWord];split
  · simp only [allDigits (p ∘ x) w b l]
    exact le_rfl
  exact mul_nonneg (nonnegAvg _) (lo _)


#print axioms carryStep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
