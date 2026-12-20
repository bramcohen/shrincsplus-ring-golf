import Uniform2754HighSourceOrderedEventOrdMultiFold

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (a : ℕ) (p : Phase)

/-- One factor per free helper, including helpers with empty history mass. -/
theorem real_scale (i : Helper) (F G : Pay) (c : ℚ) (h : ∀ o, F o ≤ c * G o) :
    realValue k x a i F ≤ c * realValue k x a i G := by
  unfold realValue
  rw [←weight_mul]
  apply avgMono
  intro y
  by_cases hy : i.keep y
  · simp only [hy,ite_true]
    exact h _
  simp [hy]

theorem compare_helpers (ht : a+4 ≤ 46) (xs : List Helper)
    (hi : ∀ i ∈ xs, FitsHelper k x a i) (F : Payout) (h : slices p F) :
    actualFold k x a xs F ≤ correction p ^ xs.length *
      ((xs.map (fun i => probability i.keep)).prod * refFold k a p xs F) := by
  induction xs generalizing F with
  | nil => simp [actualFold,refFold]
  | cons i xs ih =>
    let C := correction p ^ xs.length * (xs.map (fun j => probability j.keep)).prod
    let G := fun o => refFold k a p xs (fun l => F (o :: l))
    have hn : 0 ≤ C := by
      apply mul_nonneg (pow_nonneg (correction_nn p) _)
      apply List.prod_nonneg
      intro r hr
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
      exact probNN _
    have ht' : ∀ o, actualFold k x a xs (fun l => F (o :: l)) ≤ C * G o := by
      intro o
      unfold C G
      rw [mul_assoc]
      exact ih (fun j hj => hi j (List.mem_cons_of_mem _ hj)) _ (slices_cons p h o)
    rw [actualFold,refFold,List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    apply (real_scale k x a i _ G C ht').trans
    have hc := helper_le k x a p i (hi i List.mem_cons_self) ht (fold_slice k a p xs h)
    apply (mul_le_mul_of_nonneg_left hc hn).trans
    unfold C
    exact le_of_eq (by ring)

theorem front_helpers (ht : a+4 ≤ 46) (xs : List Helper)
    (hi : ∀ i ∈ xs, FitsHelper k x a i) (d : Fin 4) (F : Payout) (h : slices (some d) F) :
    actualFold k x a xs F ≤ (2046/2045 : ℚ)^(xs.length * d.val) *
      ((xs.map (fun i => probability i.keep)).prod * refFold k a (some d) xs F) := by
  rw [Nat.mul_comm,pow_mul]
  exact compare_helpers k x a (some d) ht xs hi F h

#print axioms front_helpers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
