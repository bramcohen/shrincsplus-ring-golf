import Uniform2754ChainRepairGapStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {X H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {p : X → Path} {key : X → Fin u} {w : Path}

def ask (w : Path) (b : ℕ) (m d : Mask)
    (f : (H → Fin (radix b)) → Fin (radix b) → (H → Path) → ℚ)
    (a : H → Path) (z : H → Fin (radix b)) :=
  if Duties w (4*b) m a then avg (fun t => Masks.ind (digitMask a w b d z t) * f z t a) else 0

theorem indexedStep [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u) (hb : b<11)
    (d m : Mask) (mark : Marks H) (ok : safe mark)
    {f : (H → Fin (radix b)) → Fin (radix b) → (H → Path) → ℚ} {F : (H → Status) → ℚ}
    (lo : ∀ z t a, 0≤f z t a) (hi : ∀ a, 0≤F a)
    (next : ∀ z t, Carries p key w (b+1) (f z t) F) :
    Carries p key w b (fun a => avg (ask w b m d f a))
      (fun g => jointSum g u b (flipWord w (4*b)) m mark (quoteWord b d F g mark) /
        (radix b:ℚ)^Fintype.card H) := by
  intro S A M g old
  have hp (j) (x) (hx : x∈S j) := (old j).width x ((old j).carry.1 hx)
  have h (j) := (old j).carry.exact
  simp only [avg,←sum_div,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have nz (j) := (Nat.cast_nonneg _).trans (totalHistory hu hw (h j))
  refine exactDuty hu hw hp hb h mark nz ok
    (fun x z => ask w b m d f (p ∘ x) z) ?_ ?_ (quoteWord b d F g mark) ?_ ?_
  · intro x z
    rw [ask];split
    · exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (by unfold Masks.ind;split <;> norm_num) (lo z i _)) (by positivity)
    exact le_rfl
  · intro x z e
    exact Classical.byContradiction fun n => e (if_neg n)
  · intro r z;exact mul_nonneg (nonnegAvg _) (hi _)
  intro r T N sub ne model _ rate z

  have v (t) := next z t T (fun j => extend p w (A j) b (r j)) N (afterwards b g mark r)
    (fun j => by rw [rate j];exact (old j).progress hu hw hb (sub j) (ne j) (model j) _ (ok r j))

  let L (x : H → X) (t : Fin (radix b)) := Masks.ind (matchesMask b d r z t) * f z t (p ∘ x)
  refine le_trans (b:=∑ x∈Fintype.piFinset T,avg (L x)) ?_ ?_
  · refine sum_le_sum fun x hx => ?_
    have l (j : H) := model j (x j) (Fintype.mem_piFinset.mp hx j)
    rw [ask];split
    · simp only [allDigits (p ∘ x) w b l,L];exact le_rfl
    exact div_nonneg (sum_nonneg fun t _ => mul_nonneg (by unfold Masks.ind;split <;> norm_num)
      (lo z t _)) (by positivity)
  have sw : (∑ x∈Fintype.piFinset T,avg (L x)) = avg (fun t => ∑ x∈Fintype.piFinset T,L x t) := by
    unfold avg; rw [←sum_div,sum_comm]
  rw [quoteWord,mul_left_comm,←avgRight,sw]
  refine avgMono fun t => ?_
  unfold L
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (v t) (by unfold Masks.ind;split <;> norm_num)
#print axioms indexedStep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
