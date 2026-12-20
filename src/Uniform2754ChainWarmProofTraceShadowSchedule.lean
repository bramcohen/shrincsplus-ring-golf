import Uniform2754ChainWarmProofTraceShadowDiagonal
import Uniform2754ChainWarmProofTraceShadowTransition

namespace WarmCore.Intake.Shadow
open Finset

variable {σ : Type} {size : σ → ℕ} {x : σ}

namespace Row

theorem next_empty (N : ℕ) (K : σ → ℕ → ℚ) (u : ℕ) :
    (empty size x).nextK N K u = 0 := by simp [nextK, empty]

theorem next_single (y : σ) (e : Edge (size x)) (h : e.s = size y)
    (N : ℕ) (K : σ → ℕ → ℚ) (u : ℕ) :
    (single (x := x) y e h).nextK N K u = pushK N e (K y) u := by
  simp [nextK, single]

theorem next_append (A B : Row σ size x) (N : ℕ) (K : σ → ℕ → ℚ) (u : ℕ) :
    (A.append B).nextK N K u = A.nextK N K u + B.nextK N K u := by
  simp only [nextK, append, sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    simp only [if_pos (mem_range.mp hi)]
  · apply sum_congr rfl
    intro i _
    simp only [if_neg (show ¬ A.count+i < A.count by omega), Nat.add_sub_cancel_left]

theorem next_collect (f : ℕ → Row σ size x) (n N : ℕ) (K : σ → ℕ → ℚ) (u : ℕ) :
    (collect f n).nextK N K u = ∑ i ∈ range n, (f i).nextK N K u := by
  induction n with
  | zero => simp [collect, next_empty]
  | succ n ih => rw [collect, next_append, ih, sum_range_succ]

end Row

def headEntry (c C h t : ℕ) (ρ : ℚ) (d r : ℕ) : ℚ :=
  if h+t ≤ r then
    ((C.choose h * 4^h * ((c-C).choose t * 2^t) : ℕ) : ℚ) *
      d.choose (r-(h+t)) * ρ^(r-(h+t))
  else 0

variable (base m : ℕ) (dest : size x = base + m)
  (src : ℕ → ℕ → σ) (hs : ∀ c C, size (src c C) = base + c)
  {ρ w : ℚ} (hρ : 1 ≤ ρ) (hw : 0 ≤ w)

theorem next_incoming (N : ℕ) (hm : m ≤ N) (K : σ → ℕ → ℚ) (u c C h t : ℕ)
    (hc : h+t ≤ c) :
    ∑ j ∈ range (N+1), (incoming base m dest src hs hρ hw c C h t j).nextK N K u =
      ∑ v ∈ range (m+1), (∑ d ∈ range (N+1), if c+d+v = m+u then
        K (src c C) d * headEntry c C h t ρ d (m-v) else 0) * AgeTerm.diagonal ρ v * w := by
  by_cases ht : h+t ≤ m
  · let j := m-(h+t)
    have hj : h+t+j = m := by unfold j; omega
    rw [sum_eq_single_of_mem j (mem_range.mpr (by omega)) (by
      intro i _ hi
      rw [incoming, dif_neg (fun hh => hi (by omega)), Row.next_empty])]
    rw [incoming, dif_pos ⟨hj,hc⟩, Row.next_single]
    let z : AgeTerm := ⟨base,c,C,h,t,j,hc⟩
    refine (AgeTerm.push_diagonal z hρ hw N (K (src c C)) u).trans ?_
    dsimp only [z]
    rw [hj]
    refine Eq.trans ?_ (sum_subset (range_mono (show j+1 ≤ m+1 by omega)) ?_)
    · apply sum_congr rfl
      intro v hv
      simp only [mem_range] at hv
      simp only [headEntry, if_pos (show h+t ≤ m-v by omega),
        show m-v-(h+t) = j-v by omega, AgeTerm.headCoeff, AgeTerm.flags]
    · intro v hv0 hv
      simp only [mem_range] at hv0 hv
      simp [headEntry, show ¬ h+t ≤ m-v by omega]
  · have hh (v : ℕ) : ¬ h+t ≤ m-v := by omega
    have hi (j : ℕ) : ¬ (h+t+j = m ∧ h+t ≤ c) := by omega
    simp [incoming, hi, Row.next_empty, headEntry, hh]


/-- One lane before the final diagonal convolution. -/
def agePlane (N base : ℕ) (src : ℕ → ℕ → σ) (ρ : ℚ) (K : σ → ℕ → ℚ)
    (U v r : ℕ) : ℚ :=
  ∑ c ∈ range (N-base+1), ∑ C ∈ range (min c 1+1), ∑ h ∈ range (C+1),
    ∑ t ∈ range (c-C+1), ∑ d ∈ range (N+1), if c+d+v = U then
      K (src c C) d * headEntry c C h t ρ d r else 0

def ageY (N base : ℕ) (src : ℕ → ℕ → σ) (ρ : ℚ) (K : σ → ℕ → ℚ)
    (U m : ℕ) : ℚ :=
  ∑ v ∈ range (m+1), agePlane N base src ρ K U v (m-v) * AgeTerm.diagonal ρ v

theorem next_incomingAge (N : ℕ) (hm : m ≤ N) (K : σ → ℕ → ℚ) (u : ℕ) :
    (incomingAge base m dest src hs hρ hw N).nextK N K u =
      ageY N base src ρ K (m+u) m * w := by
  simp only [incomingAge, Row.next_collect, ageY, agePlane, sum_mul]
  rw [sum_comm (s := range (m+1)) (t := range (N-base+1))]
  apply sum_congr rfl
  intro c _
  rw [sum_comm (s := range (m+1)) (t := range (min c 1+1))]
  apply sum_congr rfl
  intro C hC
  rw [sum_comm (s := range (m+1)) (t := range (C+1))]
  apply sum_congr rfl
  intro h hh
  rw [sum_comm (s := range (m+1)) (t := range (c-C+1))]
  apply sum_congr rfl
  intro t ht
  simp only [mem_range] at hC hh ht
  rw [next_incoming base m dest src hs hρ hw N hm K u c C h t (by omega)]
  simp only [sum_mul]

theorem next_transition
    (cell : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ)
    (hc : ∀ k i g c F G C, size (cell k i g c F G C) = k+i+g+c)
    (N l i g F G : ℕ) (hx : size x = l+i+g) (hl : l ≤ N)
    (rate : ℕ → ℕ → ℚ) (hr : ∀ n t, 0 ≤ rate n t) (K : σ → ℕ → ℚ) (u : ℕ) :
    (transition cell hc N l i g F G hx hρ rate hr).nextK N K u =
      ∑ n ∈ range (l+1), ∑ t ∈ range (n+1), ∑ h ∈ range (min t 1+1),
        ageY N (l-n+i+(g+t)) (fun c C => cell (l-n) i (g+t) c F (G+h) C)
          ρ K (n-t+u) (n-t) * ((feedWeight g G t h : ℚ) * rate n t) := by
  simp only [transition, Row.next_collect]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro t ht
  apply sum_congr rfl
  intro h _
  simp only [mem_range] at hn ht
  rw [dif_pos (show t ≤ n ∧ n ≤ l by omega), next_incomingAge _ _ _ _ _ _ _ _ (by omega)]

#print axioms next_transition
end WarmCore.Intake.Shadow
