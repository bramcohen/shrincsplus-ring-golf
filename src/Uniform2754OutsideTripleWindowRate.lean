import Uniform2754OutsideTripleWindowCount
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
open Repair

theorem disjointCharge {X : Type} [Fintype X] (P : X → Prop)
    (R : X → X → Prop) (f : X → ℚ) (ρ : ℚ)
    (pos : ∀ x, 0 ≤ f x) (nn : 0 ≤ ρ)
    (uniq : ∀ x y z, P x → P y → R x z → R y z → x=y)
    (bound : ∀ x, P x → f x ≤ ρ * ∑ z, if R x z then f z else 0) :
    (∑ x,if P x then f x else 0) ≤ ρ * ∑ z,f z := by
  rw [←sum_filter]
  refine (sum_le_sum (fun x hx => bound x (mem_filter.mp hx).2)).trans ?_
  rw [←mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ nn
  apply sum_le_sum
  intro z _
  by_cases ex : ∃ x, P x ∧ R x z
  · obtain ⟨x,px,rx⟩ := ex
    rw [sum_eq_single_of_mem x (mem_filter.mpr ⟨mem_univ _,px⟩),if_pos rx]
    intro y hy ne
    exact if_neg fun ry => ne (uniq y x z (mem_filter.mp hy).2 px ry rx)
  rw [sum_eq_zero (fun x hx => if_neg (fun rx => ex ⟨x,(mem_filter.mp hx).2,rx⟩))]
  exact pos z

variable {k : Fin 3} {t s n : ℕ} {r : Ticket} {e : Token}
    {W : Bucket n → ℚ} {j : Fin n} {ρ : ℚ}

/-- An average over all alternative blocks with the same endpoints suffices.
No pointwise comparison is needed against individual alternatives. -/
theorem average (mid : t+1+e.1 = s+11) (hs : s+22 ≤ 44)
    (pos : ∀ a,0 ≤ W a) (nn : 0 ≤ ρ)
    (ok : ∀ a x, At k t r e x → W (update a j x) ≤
      ρ * ∑ z, if same k s x z then W (update a j z) else 0) :
    Local k t r W j e ρ := by
  intro a
  refine disjointCharge (At k t r e) (same k s) (fun z => W (update a j z))
    ρ (fun _ => pos _) nn ?_ (ok a)
  intro x y z px py u v
  apply unique u v hs
  rw [←mid]
  exact FrameOf.siteUnique px.2.2 py.2.2

set_option linter.constructorNameAsVariable false in
theorem stable (mid : t+1+e.1 = s+11) (hs : s+22 ≤ 44)
    (pos : ∀ a,0 ≤ W a)
    (ok : ∀ a x z, At k t r e x → same k s x z → W (update a j x) ≤ W (update a j z)) :
    Local k t r W j e (1/2047) := by
  refine average mid hs pos (by norm_num) ?_
  intro a x px
  rw [←sum_filter]
  have h := sum_le_sum (s:=univ.filter (same k s x)) (fun z hz => ok a x z px (mem_filter.mp hz).2)
  rw [sum_const,nsmul_eq_mul] at h
  have c : (2047:ℚ) ≤ (univ.filter (same k s x)).card := by exact_mod_cast count k hs x
  have b := (mul_le_mul_of_nonneg_right c (pos (update a j x))).trans h
  linarith only [b]

#print axioms stable
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
