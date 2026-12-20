import Uniform2754CarrierFastFlow

/-! Re-evaluate a chosen block of return digits at the factorial product radix. -/
namespace Uniform2754.CarrierRawMenu
open Finset CarrierDerivative

theorem bucket_off {fs : List Slot} {a j e l : ℕ} (len : fs.length ≤ 4) (hj : 29 ≤ j) :
    bucket (paths fs a) j e l = 0 := by
  have aux (ps : List (List ℕ)) (h : ∀ w ∈ ps, w.length ≤ 4) : bucket ps j e l = 0 := by
    unfold bucket
    induction ps with
    | nil => simp
    | cons w ws ih =>
      have hm := index_lt marks (fun x => Nat.mod_lt _ (by decide)) w (h w (by simp))
      have ne : indices w ≠ (j,e,l) := fun he =>
        (Nat.ne_of_lt (lt_of_lt_of_le hm hj)) (congrArg Prod.fst he)
      rw [List.map_cons,List.sum_cons,if_neg ne,zero_add,ih]
      exact fun u hu => h u (by simp [hu])
  exact aux _ fun w hw => (path_length fs a w hw).trans_le len

def reprice (B : ℕ) (values : ℕ → ℕ) (a j e x : ℕ) :=
  if j < 29 then total (fun l => values (a+j) / B^(l+29*e) % B * x^l) 29 else 0

theorem reprice_eq {a B n : ℕ} {fs : List Slot} {values : ℕ → ℕ}
    (len : fs.length ≤ 4) (hn : a+29 ≤ n)
    (eq : agrees n values (fs.foldl (step n B) (point a)))
    (small : ∀ i, i < n → fs.foldl (step n 1) (point a) i < B)
    (j e x : ℕ) :
    reprice B values a j e x = ∑ l ∈ range 29, bucket (paths fs a) j e l * x^l := by
  rw [reprice]
  split
  · rename_i hj
    have ha : a+j < n := by omega
    rw [total_eq]
    refine sum_congr rfl fun l hl => ?_
    rw [eq _ ha,read_flow fs ha len (mem_range.mp hl) (small _ ha)]
  · rename_i hj
    simp [bucket_off (a:=a) len (Nat.le_of_not_gt hj)]

#print axioms reprice_eq
end Uniform2754.CarrierRawMenu
