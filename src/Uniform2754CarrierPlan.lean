import Uniform2754CarrierShiftSum

/-! One shift grid per feasible center count and demand group. -/
namespace Uniform2754.CarrierPacked
variable {n : ℕ}

def rowKeys (n cap size : ℕ) :=
  (List.range size).map fun i => (i, min cap (n-1-i))

def plan (n : ℕ) :=
  rowKeys n 5 n ++ rowKeys n 12 (n-6) ++ rowKeys n n (n-13)

def key (n i e : ℕ) :=
  (i, min (if e ≤ 5 then 5 else if e ≤ 12 then 12 else n) (n-1-i))

theorem key_ge {i e : ℕ} (h : i+e < n) : e ≤ (key n i e).2 := by
  simp only [key]
  split_ifs <;> omega

theorem row_count (n i e cap size : ℕ) :
    (rowKeys n cap size).count (i,e) =
      if i < size ∧ e = min cap (n-1-i) then 1 else 0 := by
  induction size with
  | zero => simp [rowKeys]
  | succ s ih =>
    have eq : rowKeys n cap (s+1) = rowKeys n cap s ++ [(s,min cap (n-1-s))] := by
      simp [rowKeys,List.range_succ]
    rw [eq,List.count_append,ih]
    simp only [List.count_cons,List.count_nil,beq_iff_eq,Prod.mk.injEq]
    split_ifs <;> omega

theorem key_once {i e : ℕ} (h : i+e < n) :
    (plan n).count (key n i e) = 1 := by
  rw [plan,List.count_append,List.count_append,key,row_count,row_count,row_count]
  split_ifs <;> omega

def partKey (p : Part n) := (p.i,p.N)

#print axioms key_once
end Uniform2754.CarrierPacked
