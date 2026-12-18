import Uniform2754HighSourceOrbitFresh
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
variable (k : Fin 3) (i : ℕ) (y : Ticket) (key : Key i) (v : Slot)

private theorem tally {X : Type} [Fintype X] (A B : X → Prop) :
    (∑ a ∈ univ.filter A,Masks.ind (B a)) =
    ((univ.filter fun x => A x ∧ B x).card:ℚ) := by
  simp [Masks.ind,filter_filter]

theorem positive (early : i<8) (lo : 8≤v.t) (hi : v.t≤44) (good : target k y v) :
    (∑ a ∈ live k i y key,Masks.ind (v.hit k a)) ≤
      ∑ a ∈ live k i y key,(units k y a:ℚ)/2048 := by
  let f := fun x => decide (internal k y x)
  have d : ∀ x ∈ live k i y key,f x∈univ := fun x _ => mem_univ _
  rw [←sum_fiberwise_of_maps_to d,←sum_fiberwise_of_maps_to d]
  apply sum_le_sum
  intro hot _
  have eq : (live k i y key).filter (fun x => f x=hot)=univ.filter (lane k i y key hot) := by
    ext x
    cases hot <;> simp [lane,f]
  rw [eq]
  have z (x : Ticket) (m : x∈univ.filter (lane k i y key hot)) :
      (units k y x:ℚ)/2048=(rate hot:ℚ)/2048 := by
    simp only [mem_filter,mem_univ,true_and,lane] at m
    have q := m.2
    simp only [units,rate,q]
  have r := laneCount k i y key v hot early lo hi good
  rw [sum_congr rfl z,sum_const,nsmul_eq_mul,←mul_div_assoc,le_div_iff₀ (by norm_num)]
  have h : (∑ a ∈ univ.filter (lane k i y key hot),Masks.ind (v.hit k a)) =
      ((univ.filter fun x => lane k i y key hot x ∧ v.hit k x).card:ℚ) := by
    exact tally (lane k i y key hot) (v.hit k)
  rw [h]
  exact_mod_cast r

theorem targetSupport (early : i<8) (lo : 8≤v.t) (hi : v.t≤44) (good : target k y v) :
    Support k i y (units k y) key v := by
  have q := silentSite k i y v.t lo hi v.u key
  have h := positive k i y key v early lo hi good
  unfold live Slot.hit at h
  rw [sum_filter,sum_filter] at h
  have b := add_le_add q h
  rw [←sum_add_distrib,←sum_add_distrib] at b
  unfold Support
  refine le_trans (le_of_eq ?_) (le_trans b (le_of_eq ?_))
  · apply sum_congr rfl
    intro x _
    by_cases w : quiet k i y x
    · have g : ¬survivor k y x := w.2.1
      simp [w,g]
    by_cases z : survivor k y x <;> by_cases e : signature k i y x=key <;> simp [w,Masks.ind,z,e]
  apply sum_congr rfl
  intro x _
  by_cases w : quiet k i y x
  · have g : ¬survivor k y x := w.2.1
    simp [charge,no,Masks.ind,w,g]
  by_cases z : survivor k y x <;> by_cases e : signature k i y x=key <;> simp [charge,silentFee,no,Masks.ind,w,z,e]
#print axioms targetSupport
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
