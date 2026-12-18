import Uniform2754OutsideTripleInteriorCluster
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Schedule
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
variable {n j c l : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ} {E : Finset Token}
variable {A : Finset (Fin n)} {L : History n}
variable (S : Schedule n)

private theorem fresh (ok : Available A L)
    {i : Fin n} (hi : i ∈ A) : ∀ z ∈ L, z.2 ≠ i := by
  induction ok with
  | start => simp
  | add _ _ _ ih =>
    intro z h
    rcases List.mem_cons.mp h with rfl|l
    · exact (mem_erase.mp hi).1.symm
    exact ih (mem_erase.mp hi).2 _ l

theorem groupSum (good : Cluster j c l E) (i : Fin n) (a : Bucket n) :
    (∑ e∈E,if realizes k j r ((e,i)::L) a then W a else 0) =
      if anyAt k j r E (a i) ∧ realizes k j r L a then W a else 0 := by
  have h (e : Token) : realizes k j r ((e,i)::L) a ↔ At k j r e (a i) ∧ realizes k j r L a :=
    by simp [realizes]
  split
  · rename_i yes
    obtain ⟨⟨e,mem,hit⟩,rest⟩ := yes
    rw [sum_eq_single_of_mem e mem,if_pos ((h _).mpr ⟨hit,rest⟩)]
    intro x hx ne
    apply if_neg
    intro z
    exact ne (Repair.one (a:=a) (h:=i) (good x hx).1 (good e mem).1 ((h x).mp z).1 hit)
  rename_i no
  refine sum_eq_zero fun e mem => if_neg (fun z => ?_)
  exact no ⟨⟨_,mem,((h e).mp z).1⟩,((h e).mp z).2⟩

theorem groupPivot (supported : S.Supported k r W) (pre : ∀ i, ∀ s∈S.times i,s < j)
    (hj : j≤27) (good : Cluster j c l E) (ok : Available A L) {i : Fin n} (hi : i∈A) :
    (∑ e∈E, mass W (realizes k j r ((e,i)::L))) ≤
      unit (S.span (j+c) i) (duration j c) * mass W (realizes k j r L) := by
  unfold mass
  rw [sum_comm]
  simp_rw [groupSum good]
  apply pivot_bound _ _ i
  intro a
  have stable (x : Ticket) : realizes k j r L (update a i x) ↔ realizes k j r L a := by
    unfold realizes
    exact forall_congr' fun z => forall_congr' fun hz => by rw [update_of_ne (fresh ok hi z hz)]
  by_cases h : realizes k j r L a
  · simpa only [update_self,stable,h,and_true,if_true] using S.clusterLocal supported pre hj good i a
  simp only [stable,h,and_false,if_false,sum_const_zero,mul_zero,le_refl]

theorem clusterRow (supported : S.Supported k r W) (pre : ∀ i, ∀ s∈S.times i,s < j)
    (hj : j≤27) (good : Cluster j c l E) (ok : Available A L) :
    (∑ e∈E,∑ i∈A, mass W (realizes k j r ((e,i)::L))) ≤
      rate n j L.length (c,0) * mass W (realizes k j r L) := by
  rw [sum_comm]
  apply le_trans (sum_le_sum fun i hi => S.groupPivot supported pre hj good ok hi)
  rw [←sum_mul]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun a _ => ite_nonneg (supported.nn a) le_rfl)
  let v := duration j c
  have lv : 7 ≤ v := by unfold v duration;omega
  have hv : v ≤ 11 := by unfold v duration;omega
  have small : unit 11 v ≤ unit 9 v := by interval_cases v <;> norm_num [unit]
  have med : unit 11 v ≤ unit 10 v := by interval_cases v <;> norm_num [unit]
  have bound := tierSum (S:=A) (S.scarce (j+c) 9) (S.scarce (j+c) 10) small med
  rw [left n ok] at bound
  refine le_trans (le_of_eq (sum_congr rfl ?_)) bound
  intro i _
  unfold spanRate span v
  split_ifs <;> rfl

#print axioms clusterRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Schedule
