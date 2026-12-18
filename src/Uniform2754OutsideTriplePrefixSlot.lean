import Uniform2754OutsideTriplePrefix
import Uniform2754OutsideTripleInteriorSlot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Prefix
open Finset Contacts Batch Function Tensor Paths Repair
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 23000
variable {n : ℕ} {k : Fin 3} {j m : ℕ} {r : Ticket} {W : Bucket n → ℚ}

private theorem injectStep {x y : Site} {b : Bool} (e : Alias29.step x b = Alias29.step y b) : x=y := by
  have h := Geometry.childInjective (eqChild _ _ _ _ e)
  apply Fin.ext
  unfold Geometry.same at h
  omega

private theorem slotUnique {c b : Bool} {u v : Site}
    (x : slotSite k r c b u) (y : slotSite k r c b v) : u=v := by
  cases c
  · exact injectStep ((show _ = Alias29.step u b from x).symm.trans y)
  change ∃ p, Alias29.step p (!b) = Sibling (Event.path k r) 10 ∧ u = Alias29.step p b at x
  change ∃ p, Alias29.step p (!b) = Sibling (Event.path k r) 10 ∧ v = Alias29.step p b at y
  obtain ⟨p,h,rfl⟩ := x
  obtain ⟨q,g,rfl⟩ := y
  rw [injectStep (h.trans g.symm)]

def cost (m : ℕ) : ℚ := 1 / ((2^m / 2049 : ℕ):ℚ)

set_option linter.constructorNameAsVariable false in
theorem single (i : Fin n) (c b : Bool) (hm : 15 ≤ m) (hi : m ≤ 22)
    (nn : ∀ a, 0 ≤ W a) (stable : ∀ a x y, fixed k m x y → W (update a i x) = W (update a i y)) :
    (∑ a, if slotSite k r c b ((Event.path k (a i)).site 11) then W a else 0)
      ≤ cost m * ∑ a,W a := by
  have pos : (0:ℚ) < ((2^m / 2049 : ℕ):ℚ) := by
    exact_mod_cast (show (0:ℕ) < 2^m/2049 by interval_cases m <;> decide)
  unfold cost
  apply pivot_bound _ _ i
  intro a
  simp only [update_self]
  refine disjointCharge _ (fixed k m) (fun x => W (update a i x))
    _ (fun x => nn _) (by positivity) ?_ ?_
  · intro x y w tx ty hx hy
    exact midUnique hx hy hi (slotUnique tx ty)
  intro x _
  rw [←sum_filter]
  have e : (∑ y ∈ univ.filter (fixed k m x), W (update a i y)) =
      ∑ _y ∈ univ.filter (fixed k m x), W (update a i x) := by
    apply sum_congr rfl
    intro y hy
    rw [mem_filter] at hy
    exact (stable a x y hy.2).symm
  rw [e,sum_const,nsmul_eq_mul,one_div,←div_eq_inv_mul,le_div_iff₀ pos,mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Prefix.count k (by omega : m ≤ 44) x)) (nn _)

def named (v : Names n) := univ.image v.2

theorem invariant (hj : j ≤ 27) (hm : m ≤ 22) (v : Names n) (a : Bucket n)
    (i : Fin n) (ok : i ∈ named v → m ≤ j+1) (x y : Ticket) (h : fixed k m x y) :
    booked k j r v (update a i x) = booked k j r v (update a i y) := by
  have d : tag k ∘ update a i x = tag k ∘ update a i y := by
    funext b
    by_cases eq : b=i
    · subst b
      simp only [comp_apply,update_self]
      exact Prod.ext (later h 44 (by omega) le_rfl) (congrArg (fun z => z.2.1) h.2.1)
    simp only [comp_apply,update_of_ne eq]
  unfold booked
  rw [d]
  apply congrArg Masks.ind
  apply propext
  refine and_congr (forall_congr' (fun b => ?_)) Iff.rfl
  by_cases eq : b=i
  · subst b
    simp only [update_self]
    by_cases p : i ∈ named v
    · have lim := ok p
      have u (z : ℕ) (hz : z ≤ 1) :
          (solo k x).pos () (j+1+z) = (solo k y).pos () (j+1+z) :=
        later h (j+1+z) (by omega) (by omega)
      simp only [assigned,FrameOf.marker,u 1 le_rfl,
        u (far v.1) (by unfold far; split <;> omega),
        u (Triple.near v.1) (by unfold Triple.near; split <;> omega)]
    have ne (l) : i ≠ v.2 l := by rintro rfl;exact p (mem_image_of_mem _ (mem_univ _))
    simp [assigned,ne]
  simp only [update_of_ne eq]

#print axioms single
#print axioms invariant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Prefix
