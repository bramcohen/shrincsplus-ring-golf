import Uniform2754OutsideTripleSharp
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
open Finset
noncomputable section
set_option maxHeartbeats 1800000
section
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

theorem premium {q i z a L : ℚ} (hq : 0 < q) (hi : 0 ≤ i) (hi' : i ≤ q)
    (hz : 0 ≤ z) (hz' : z ≤ 3*q) (ha : 0 ≤ a) (ha' : a ≤ 3*q) (hL : 1 ≤ L) :
    L*(q-i) + z + a ≤ (L + a/q)*(q+z)*(1 - i/(4*q)) := by
  have b : (q+a)*(q+z) ≤ 4*q*q + 4*a*z := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz') (sub_nonneg.mpr ha'),mul_nonneg ha hz]
  have c := mul_le_mul_of_nonneg_right b hi
  have d := mul_le_mul_of_nonneg_left hi' (by positivity : 0 ≤ 4*a*z)
  have e : 0 ≤ (L-1)*q*(4*q*z+i*(3*q-z)) := by
    have := sub_nonneg.mpr hL
    have := sub_nonneg.mpr hz'
    positivity
  field_simp
  linarith only [c,d,e]

def discount (q c D : ℕ) : ℚ :=
  ∏ j ∈ range D, (1-((c:ℚ)+j)/(4*q))

theorem discountNN {q c D : ℕ} (hq : 0 < q) (cap : c+D ≤ q) :
    0 ≤ discount q c D := by
  apply prod_nonneg
  intro j hj
  have := mem_range.mp hj
  rw [sub_nonneg,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (by omega : c+j ≤ 4*q)

theorem discountStep (q c D : ℕ) :
    discount q c (D+1) = (1-(c:ℚ)/(4*q)) * discount q (c+1) D := by
  unfold discount
  rw [prod_range_succ',mul_comm]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
  congr 1
  apply prod_congr rfl
  intro i _
  ring

/- A branch may change the complete state, including release ages. Its output
may depend on all previous choices. A common budget is needed only for the
sum of child weights at the current node. -/
variable {X : Type} {q : ℕ}
structure Branch (q : ℕ) (X : Type) where
  mass : X → Fin q → ℚ
  next : X → Fin q → X
  excess : ℕ
  pos : ∀ x i,0 ≤ mass x i

def tree (s : List (Branch q X)) (A : Finset (Fin q)) (x : X) : ℚ :=
  match s with
  | [] => 1
  | v::t => ∑ i ∈ A, v.mass x i * tree t (A.erase i) (v.next x i)

def certified (s : List (Branch q X)) (L a : ℚ) :=
  ∀ v ∈ s,v.excess ≤ 3*q ∧ ∀ (x : X) (A : Finset (Fin q)),
    (∑ i ∈ A,v.mass x i) ≤ L*A.card + v.excess + a

def basic (s : List (Branch q X)) := (s.map (fun v => (q:ℚ)+v.excess)).prod

theorem treePrice (hq : 0 < q) (s : List (Branch q X)) (A : Finset (Fin q)) (x : X)
    {c : ℕ} (count : c+A.card=q) (cap : c+s.length ≤ q)
    {L a : ℚ} (hL : 1 ≤ L) (ha : 0 ≤ a) (ha' : a ≤ 3*q) (ok : certified s L a) :
    tree s A x ≤ (L+a/q)^s.length * discount q c s.length * basic s := by
  induction s generalizing A c x with
  | nil => simp [tree,discount,basic]
  | cons v t ih =>
    have hv := ok v (by simp)
    have ht : certified t L a := fun w hw => ok w (List.mem_cons_of_mem _ hw)
    simp only [List.length_cons] at cap ⊢
    have hc : c+1+t.length ≤ q := by omega
    have hn : 0 ≤ basic t := by
      unfold basic
      apply List.prod_nonneg
      intro y hy
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hy
      positivity
    have b := premium (Nat.cast_pos.mpr hq) (Nat.cast_nonneg c)
      (by exact_mod_cast (by omega : c ≤ q)) (Nat.cast_nonneg v.excess)
      (by exact_mod_cast hv.1) ha ha' hL
    rw [show (q:ℚ)-c=A.card by rw [sub_eq_iff_eq_add]; exact_mod_cast (by omega : q=A.card+c)] at b
    have l : 0 < L := by linarith
    rw [tree]
    apply le_trans _ ((mul_le_mul_of_nonneg_right ((hv.2 x A).trans b)
      (mul_nonneg (mul_nonneg (by positivity : 0 ≤ (L+a/q)^t.length) (discountNN hq hc)) hn)).trans_eq ?_)
    · rw [sum_mul]
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (ih (A.erase i) (v.next x i)
        (by rw [card_erase_of_mem hi];omega) hc ht) (v.pos ..)
    rw [pow_succ,discountStep,show basic (v::t) = ((q:ℚ)+v.excess)*basic t by simp [basic]]
    ring

#print axioms treePrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
