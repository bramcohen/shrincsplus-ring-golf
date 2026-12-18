import Uniform2754WorkerThreeFold
import Uniform2754OrdinaryHistoryThreeCost

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.CubicFee
open _root_.Uniform2754.ThreeCubic Finset
noncomputable section

def total (g i j l : ℕ) :=
  top 0 1 (calendarSlots g i j l) + top 1 0 (calendarSlots g i j l) +
    top 1 1 (calendarSlots g i j l)

def budget (g i j l : ℕ) :=
  coeff g (i+j) l i * i.factorial * j.factorial * l.factorial

private theorem finite :
    ∀ g : Fin 3, ∀ i j l : Fin 4, i.val+j.val+l.val ≤ 3 →
      total g i j l ≤ budget g i j l := by
  decide +kernel

theorem cover {g i j l : ℕ} (hg : g ≤ 2) (h : i+j+l ≤ 3) :
    total g i j l ≤ budget g i j l :=
  finite ⟨g,by omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨l,by omega⟩ h

def fees (g i j l : ℕ) :=
  ∑ s : Fin 3, coefficient (far s) (near s) g i j l

theorem perTerm {g i j l : ℕ} (hg : g ≤ 2) (h : i+j+l ≤ 3) :
    fees g i j l ≤ (coeff g (i+j) l i : ℚ) / 2048^(i+j+l) := by
  have hc : (total g i j l : ℚ) ≤ budget g i j l := by exact_mod_cast cover hg h
  have he : fees g i j l = (total g i j l : ℚ) /
      (2048^(i+j+l) * i.factorial * j.factorial * l.factorial) := by
    simp [fees, Fin.sum_univ_succ, coefficient, total, far, near, add_div, add_assoc]
  rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (2048:ℚ)^(i+j+l))).trans_eq
  unfold budget
  push_cast
  ring

/-- Sum over the B,C split before multiplying by the common D and free factors. -/
def paid (g n l B C : ℕ) :=
  ∑ i ∈ range (n+1), fees g i (n-i) l * B.descFactorial i * C.descFactorial (n-i)

theorem paid_le {g n l : ℕ} (hg : g ≤ 2) (h : n+l ≤ 3) (B C : ℕ) :
    paid g n l B C ≤ (grouped g n l B C : ℚ) / 2048^(n+l) := by
  rw [← compress, Nat.cast_sum, sum_div]
  refine sum_le_sum fun i hi => ?_
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have he := perTerm (i:=i) (j:=n-i) (l:=l) hg (by omega)
  rw [Nat.add_sub_of_le hi'] at he
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (Nat.cast_nonneg (B.descFactorial i))) (Nat.cast_nonneg (C.descFactorial (n-i)))).trans_eq
  push_cast
  ring

open _root_.Uniform2754.ThreeFold _root_.Uniform2754.BlockFold

def incoming (H j : ℕ) (pre : ℕ → ℕ → ℚ) (s : State) : ℚ :=
  let w := s.1
  let U := H-w.k-3
  ∑ n ∈ range 4, ∑ l ∈ range (4-n),
    let f := s.2+w.x+w.y-n
    let d := w.z-l
    if w.k+3 ≤ H ∧ n ≤ w.x+w.y ∧ l ≤ w.z ∧ f+d ≤ U then
      pre w.k f * paid (lag j) n l w.x w.y * w.z.descFactorial l *
        (U-f).descFactorial d / 2048^d
    else 0

theorem incoming_le {j : ℕ} (hj : lag j ≤ 2) {pre : ℕ → ℕ → ℚ}
    (hp : ∀ a f, 0 ≤ pre a f) (H : ℕ) (s : State) :
    incoming H j pre s ≤ _root_.Uniform2754.ThreeFold.weight H j pre s := by
  unfold incoming _root_.Uniform2754.ThreeFold.weight
  dsimp only
  refine sum_le_sum fun n hn => sum_le_sum fun l hl => ?_
  split
  · rename_i h
    have e := paid_le hj (n:=n) (l:=l) (by have := mem_range.mp hl; omega) s.1.x s.1.y
    refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left e (hp _ _)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (by positivity)) ?_
    apply le_of_eq
    rw [show n+s.1.z = (n+l)+(s.1.z-l) by omega, pow_add]
    ring
  · exact le_rfl

theorem incoming_price {j : ℕ} (hj : lag j ≤ 2) {pre : ℕ → ℕ → ℚ}
    (hp : ∀ a f, 0 ≤ pre a f) (H : ℕ) {T : Values} (ht : ∀ s, 0 ≤ T s) :
    EntryMix (_root_.Uniform2754.ThreeFold.start H) (incoming H j pre) T ≤ _root_.Uniform2754.ThreeFold.price H j pre T :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (incoming_le hj hp H s) (ht s)

#print axioms perTerm
#print axioms incoming_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.CubicFee
