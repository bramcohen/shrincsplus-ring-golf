import Uniform2754HighSourceOrderedEventOrdExitRun

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


variable (k : Fin 3) {n : ℕ} (b : Fin 11)

theorem joint_exit (z : Population n) : exitCell k b.val z = jointCell k b z := by
  funext w
  simp only [exitCell,jointCell,targetPast,helperCell,and_assoc]

theorem earlier_exit {s d : ℕ} (hs : s ≤ d) {z w : Population n}
    (h : exitCell k d z w) : exitCell k s z w :=
  ⟨h.1,fun t ht => h.2.1 t (by omega),
    fun i => log_prefix k z.1 _ _ (h.2.2 i) (by omega)⟩

theorem exit_weighted (R : Rule) (V : ℕ → ℕ → ℚ) (G : Population n → ℚ)
    (hf : ∀ i, 0 ≤ R.fee i)
    (h : exitChecks k n V (b.val+1) G) (z : Population n) :
    weight (jointCell k b z) (fun w => charge k b w R * G w) ≤
    weight (jointCell k b z)
      (fun w => charge k b w R * V (b.val+1) (clipped k (4*(b.val+1)) w)) := by
  let A := fun w => if jointCell k b z w then charge k b w R else 0
  have hw (F : Population n → ℚ) :
      weight (jointCell k b z) (fun w => charge k b w R * F w) =
      avg (fun w => A w * F w) := by
    unfold weight
    apply congrArg avg
    funext w
    simp only [A,ite_mul,zero_mul]
  rw [hw,hw (fun w => V (b.val+1) (clipped k (4*(b.val+1)) w))]
  apply weighted_history (exitKey k (b.val+1))
  · intro x y he
    have ho := (exitKey_eq k (b.val+1) x y).mp he
    have he' := (exitKey_eq k b.val x y).mpr (earlier_exit k (Nat.le_succ _) ho)
    simp only [A,←joint_exit,←exitKey_eq,he',charge,exit_observed k _ ho b (Nat.lt_succ_self _)]
  · intro x
    unfold A
    split
    · exact immediate_nn _ hf _
    exact le_rfl
  intro x
  have he : (fun w => exitKey k (b.val+1) w = exitKey k (b.val+1) x) =
      exitCell k (b.val+1) x := funext fun w => propext (exitKey_eq k _ x w)
  rw [he]
  apply le_of_le_of_eq (h x)
  unfold weight
  apply congrArg avg
  funext w
  by_cases hx : exitCell k (b.val+1) x w
  · simp only [hx,if_true,exit_clipped k _ hx]
  simp [hx]

#print axioms exit_weighted
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
