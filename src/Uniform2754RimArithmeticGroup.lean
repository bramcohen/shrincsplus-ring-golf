import Uniform2754RimArithmeticScaleRows
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
set_option maxHeartbeats 200000
variable {α β : Type}

theorem eval_add (L : Hist α) (g h : α → ℤ) :
    eval L (fun x => g x + h x) = eval L g + eval L h := by
  induction L with
  | nil => simp [eval_nil]
  | cons z L ih => simp only [eval_cons,ih]; ring

theorem eval_left (L : Hist α) (m : ℤ) (g : α → ℤ) :
    eval L (fun x => m * g x) = m * eval L g := by
  induction L with
  | nil => simp [eval_nil]
  | cons z L ih => simp only [eval_cons,ih]; ring

theorem eval_right (L : Hist α) (m : ℤ) (g : α → ℤ) :
    eval L (fun x => g x * m) = eval L g * m := by
  induction L with
  | nil => simp [eval_nil]
  | cons z L ih => simp only [eval_cons,ih]; ring

theorem eval_map_sum (L : Hist α) (s : List β) (g : α → β → ℤ) :
    eval L (fun x => (s.map (g x)).sum) = (s.map fun i => eval L (fun x => g x i)).sum := by
  induction s with
  | nil => simp [eval]
  | cons z s ih => simp only [List.map_cons,List.sum_cons,eval_add,ih]

/-- Group adjacent equal keys. Correct even without any ordering premise. -/
def pushKey [DecidableEq α] (z : (α × β) × ℤ) :
    List (α × Hist β) → List (α × Hist β)
  | [] => [(z.1.1,[(z.1.2,z.2)])]
  | (k,l)::xs =>
    if z.1.1 = k then (k,(z.1.2,z.2)::l)::xs
    else (z.1.1,[(z.1.2,z.2)])::(k,l)::xs

def grouped [DecidableEq α] (l : Hist (α × β)) := l.foldr pushKey []

private theorem pushKey_sum [DecidableEq α] (z : (α × β) × ℤ) (xs : List (α × Hist β))
    (g : α → β → ℤ) :
    ((pushKey z xs).map fun t => eval t.2 (g t.1)).sum =
    z.2 * g z.1.1 z.1.2 + (xs.map fun t => eval t.2 (g t.1)).sum := by
  cases xs with
  | nil => simp [pushKey,eval_cons,eval_nil]
  | cons x xs =>
    obtain ⟨k,l⟩ := x
    by_cases e : z.1.1 = k <;> simp [pushKey,e,eval_cons,eval_nil,add_assoc]

theorem grouped_sum [DecidableEq α] (L : Hist (α × β)) (g : α → β → ℤ) :
    ((grouped L).map fun t => eval t.2 (g t.1)).sum = eval L (fun x => g x.1 x.2) := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    unfold grouped at *
    rw [List.foldr_cons,pushKey_sum,ih,eval_cons]

def costMoment (A : ℕ) (D : Hist ℕ) (r : ℕ) : ℤ :=
  eval D (fun d => ((A:ℤ)-d)^r)

/-- The q matrix in the exact replay. Columns count aliases not taken
by the rank kernel. Destinations retain their physical orientation. -/
def merge (A : ℕ) (T : Moments) (L : Hist (Cut × ℕ)) (i b : ℕ) : ℤ :=
  ((grouped L).map fun t => ((List.range (b+1)).map fun j =>
    ((b.choose j:ℤ) * costMoment A t.2 (b-j)) * T t.1 i j).sum).sum

theorem merge_eq (A : ℕ) (T : Moments) (L : Hist (Cut × ℕ)) (i b : ℕ) :
    merge A T L i b =
    eval L (fun x => ((List.range (b+1)).map fun j =>
      (b.choose j : ℤ) * ((A:ℤ)-x.2)^(b-j) * T x.1 i j).sum) := by
  rw [← grouped_sum L (fun v d => ((List.range (b+1)).map fun j =>
    (b.choose j : ℤ) * ((A:ℤ)-d)^(b-j) * T v i j).sum)]
  simp only [merge,costMoment,eval_map_sum,eval_right,eval_left]

def applyKernel (p : Pattern) (q : ℕ → ℕ → ℤ) (c h : ℕ) :=
  ((List.range (h+1)).map fun f => (h.choose f : ℤ) *
    ((List.range (c+f+1)).map fun i => (kernel p c f i : ℤ) * q i (h-f)).sum).sum

theorem applyKernel_eq (p : Pattern) (A : ℕ) (T : Moments) (L : Hist (Cut × ℕ)) (c h : ℕ) :
    applyKernel p (merge A T L) c h = eval L (fun x => contract A T p x.1 x.2 c h) := by
  simp only [applyKernel,merge_eq,contract,eval_map_sum,eval_left]

def pooled (hs : List ℕ) (A : ℕ) (T : Moments) : Moments := fun u c h =>
  ((grouped (rows hs u)).map fun t => applyKernel t.1 (merge A T t.2) c h).sum

theorem pooled_eq (hs : List ℕ) (A : ℕ) (T : Moments) : pooled hs A T = block hs A T := by
  funext u c h
  rw [block_eq]
  simp only [pooled,applyKernel_eq]
  exact grouped_sum (α:=Pattern) (β:=Cut × ℕ) (rows hs u) (fun p x => contract A T p x.1 x.2 c h)

theorem numerator_eq (c h : ℕ) :
    numerator c h = pooled [9,8,7,6] 179 (pooled [5,4,3,2] 56 guards) (0,0) c h := by
  simp only [numerator,earlier,later,pooled_eq,show 256 - 77 = (179:ℕ) from rfl]

#print axioms numerator_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
