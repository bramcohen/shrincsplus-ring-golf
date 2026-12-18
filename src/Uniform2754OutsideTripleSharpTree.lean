import Uniform2754OutsideTripleSharp
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
open Finset
noncomputable section
set_option maxHeartbeats 1400000

/-- A history can retain order and earlier choices. The finite set A lists labels
still free in this word. W and N allow releases from two different earlier slots. -/
structure Offer (q : ℕ) (X : Type) where
  W : X → Finset (Fin q)
  N : X → Finset (Fin q)
  wt : X → Fin q → ℚ
  next : X → Fin q → X
  nn : ∀ x i, 0 ≤ wt x i
  cap : ∀ x i, wt x i ≤ 1 + (if i ∈ W x then 3 else 0) + (if i ∈ N x then 1 else 0)

variable {q : ℕ} {X : Type}

def total (s : List (Offer q X)) (A : Finset (Fin q)) (x : X) : ℚ :=
  match s with
  | [] => 1
  | v::t => ∑ i ∈ A, v.wt x i * total t (A.erase i) (v.next x i)

theorem row (v : Offer q X) (A : Finset (Fin q)) (x : X) :
    (∑ i ∈ A,v.wt x i) ≤ (A.card:ℚ) + 3*(v.W x).card + (v.N x).card := by
  apply (sum_le_sum (s:=A) (fun i _ => v.cap x i)).trans
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  rw [mul_comm _ (3:ℚ)]
  gcongr <;> exact fun i hi => (mem_filter.mp hi).2

def good (s : List (Offer q X)) (m n : ℕ) :=
  ∀ v ∈ s,∀ x,(v.W x).card ≤ m ∧ (v.N x).card ≤ n

theorem serial (s : List (Offer q X)) (A : Finset (Fin q)) (x : X)
    {m n : ℕ} (ok : good s m n) :
    total s A x ≤ ∏ j ∈ range s.length, ((↑(A.card-j):ℚ) + 3*m + n) := by
  induction s generalizing A x with
  | nil => simp [total]
  | cons v t ih =>
    have u := ok v (by simp) x
    have b : good t m n := fun w hw => ok w (List.mem_cons_of_mem _ hw)
    rw [total,List.length_cons,prod_range_succ',mul_comm]
    simp only [Nat.sub_zero]
    apply le_trans _ (mul_le_mul_of_nonneg_right ((row v A x).trans
      (show (A.card:ℚ)+3*(v.W x).card+(v.N x).card ≤ (A.card:ℚ)+3*m+n by gcongr <;> omega))
      (prod_nonneg (fun j _ => by positivity)))
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (v.nn ..)
    apply (ih (A.erase i) (v.next x i) b).trans_eq
    apply prod_congr rfl
    intro j _
    rw [card_erase_of_mem hi,show A.card-1-j=A.card-(j+1) by omega]

/-- Each previously occupied or selected helper reduces the available pool
even if none of the released labels carries an extra charge. -/
theorem keepDiscount {q c j m n : ℕ} (hq : 0 < q) (small : c+j ≤ q)
    (bonus : 3*m+n ≤ 3*q) :
    (↑(q-c-j):ℚ)+3*m+n ≤
      ((q:ℚ)+3*m+n) * (1 - ((c:ℚ)+j)/(4*q)) := by
  rw [Nat.cast_sub (by omega : j ≤ q-c),Nat.cast_sub (by omega : c ≤ q)]
  have e : (3:ℚ)*m+n ≤ 3*q := by exact_mod_cast bonus
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left e
    (by positivity : (0:ℚ) ≤ (c:ℚ)+j)]

#print axioms serial
#print axioms keepDiscount
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
