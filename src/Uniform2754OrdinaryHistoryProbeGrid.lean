import Uniform2754OrdinaryHistoryProbeSeries
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Compare
variable {A B T : Type} [Fintype A] [Fintype B] {d : ℕ}
variable (M : Machine A B T)
def grid (g : Fin d → A → ℚ) (u : B → ℚ) (x : Trace A B d) :=
  (∏ i,g i (x.1 i)) * u x.2

def iterate (u : B → ℚ) : (m : ℕ) → (Fin m → A → ℚ) → T → ℚ
  | 0,_,s => ∑ b,u b * M.endPrice s b
  | m+1,g,s => ∑ a,(g 0 a * M.cost s a) * iterate u m (fun i => g i.succ) (M.next s a)

theorem gridPrice (u : B → ℚ) (g : Fin d → A → ℚ) (s : T) :
    single M s (grid g u) = iterate M u d g s := by
  induction d generalizing s with
  | zero =>
    rw [single,Fintype.sum_prod_type,iterate]
    simp [grid,read,Machine.price]
  | succ d ih =>
    rw [single,Fintype.sum_prod_type,iterate]
    let e := Fin.consEquiv (fun _ : Fin (d+1) => A)
    rw [←Equiv.sum_comp e,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [←ih,single,Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro w _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    have l : List.ofFn (e (a,w)) = a :: List.ofFn w := by
      rw [List.ofFn_succ]
      simp [e]
    simp only [grid,read,Fin.prod_univ_succ,l,Machine.price]
    simp only [e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    ring

#print axioms gridPrice
end Compare
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
