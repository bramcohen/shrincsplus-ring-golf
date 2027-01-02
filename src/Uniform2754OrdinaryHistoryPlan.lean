import Uniform2754OrdinaryHistorySlot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 13500
section
variable {H : Type} [DecidableEq H] {S : Finset H} {f : H → ℕ} {h k c : ℕ}

/-- Choose an unordered subset of the top credit class. Stop as soon as
    the chosen credits pay the remaining invoice. Otherwise exhaust that
    class and pass to the lower credits, keeping the exact residual. -/
def topMass (S : Finset H) (f : H → ℕ) (h k c : ℕ) (F : Finset H → ℕ → ℚ) :=
  ∑ V ∈ ((S.filter fun i => f i=h).powerset.filter fun V => V.card ≤ c),
    if k ≤ V.card*h then 1 else F (S \ V) (k-V.card*h)

theorem splitPaid (paid : k ≤ ∑ i ∈ S,f i) (cap : k ≤ c*h) (bound : ∀ i ∈ S,f i ≤ h)
    {F : Finset H → ℕ → ℚ} (low : ∀ V r,0 ≤ F V r)
    (next : ∀ V ⊆ S,∀ r, r ≤ ∑ i ∈ V,f i → (∀ i ∈ V,f i < h) → 1 ≤ F V r) :
    1 ≤ topMass S f h k c F := by
  let A := S.filter fun i => f i=h
  obtain ⟨V,sub,eq⟩ := exists_subset_card_eq (min_le_right c A.card)
  have mem : V ∈ A.powerset.filter fun V => V.card ≤ c :=
    mem_filter.mpr ⟨mem_powerset.mpr sub,eq.le.trans (min_le_left ..)⟩
  unfold topMass
  refine le_trans ?_ (single_le_sum (fun W _ => ?_) mem)
  · split
    · exact le_rfl
    rename_i more
    have u : V=A := by
      apply eq_of_subset_of_card_le sub
      by_cases l : c ≤ A.card
      · rw [min_eq_left l] at eq
        exact (more (eq.symm ▸ cap)).elim
      rw [eq,min_eq_right (le_of_not_ge l)]
    subst V
    apply next _ sdiff_subset
    · have p := sum_sdiff (f:=f) (show A ⊆ S from filter_subset ..)
      have e : (∑ i ∈ A,f i) = A.card*h := by
        rw [sum_congr rfl (show ∀ i ∈ A, f i=h from fun i hi => (mem_filter.mp hi).2),
          sum_const,smul_eq_mul]
      omega
    intro i hi
    obtain ⟨m,n⟩ := mem_sdiff.mp hi
    exact lt_of_le_of_ne (bound i m) (fun a => n (mem_filter.mpr ⟨m,a⟩))
  split
  · exact zero_le_one
  exact low _ _

/-- A proportional draw may replace a split. The continuation can
    charge the worst remaining credit, independent of the ticket chosen. -/
def drawMass (S : Finset H) (f : H → ℕ) (h k : ℕ) (F : Finset H → ℕ → ℚ) :=
  ∑ i ∈ S,((min (f i) k:ℕ):ℚ) / k * F (S.erase i) (k-h)

theorem drawPaid [Fintype H] (paid : k ≤ ∑ i ∈ S,f i) (pos : 0<k) (bound : ∀ i ∈ S,f i ≤ h)
    {F : Finset H → ℕ → ℚ} (next : ∀ V ⊆ S,∀ r,r ≤ ∑ i ∈ V,f i → 1 ≤ F V r) :
    1 ≤ drawMass S f h k F := by
  have l : (1:ℚ) ≤ (∑ i ∈ S,(min (f i) k : ℕ) : ℕ) / (k:ℚ) := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast clipSum f k paid
  rw [Nat.cast_sum,sum_div] at l
  refine l.trans (sum_le_sum fun i hi => ?_)
  refine le_mul_of_one_le_right (by positivity) (next _ (erase_subset ..) _ ?_)
  have := sum_erase_add _ f hi
  have := bound i hi
  omega

#print axioms splitPaid
#print axioms drawPaid
end

variable {H : Type} [Fintype H] [DecidableEq H]

inductive Move where
  | stop
  | draw
  | split (cap : ℕ)

/-- A strategy sees the remaining credit ceiling and invoice. It can
    stop, draw one witness proportionally or collect an entire top class. -/
def coverage (rule : ℕ → ℕ → Move) (f : H → ℕ) :
    ℕ → ℕ → Finset H → ℕ → ℚ
  | 0,_,_,_ => 1
  | n+1,h,S,k =>
    if k=0 then 1 else
    match rule h k with
    | .stop => 1
    | .draw => drawMass S f h k (coverage rule f n h)
    | .split c =>
      if k ≤ c*h then topMass S f h k c (coverage rule f n (h-1))
      else 1

theorem coveragePaid (rule : ℕ → ℕ → Move) (f : H → ℕ)
    (n h : ℕ) (S : Finset H) (k : ℕ) :
    0 ≤ coverage rule f n h S k ∧
    (k ≤ ∑ i ∈ S,f i → (∀ i ∈ S,f i ≤ h) → 1 ≤ coverage rule f n h S k) := by
  induction n generalizing h S k with
  | zero => simp [coverage]
  | succ n ih =>
    rw [coverage]
    split
    · simp
    rename_i pos
    split
    · simp
    · constructor
      · exact sum_nonneg fun i _ => mul_nonneg (by positivity) (ih h (S.erase i) (k-h)).1
      intro p bounded
      exact drawPaid p (Nat.pos_of_ne_zero pos) bounded fun V v r pay =>
        (ih h V r).2 pay fun i hi => bounded i (v hi)
    split
    · rename_i cap
      constructor
      · apply sum_nonneg
        intro V _
        split
        · exact zero_le_one
        exact (ih _ _ _).1
      intro p bounded
      exact splitPaid p cap bounded (fun V r => (ih _ _ _).1) fun V _ r pay v =>
        (ih _ V r).2 pay fun i hi => Nat.le_sub_one_of_lt (v i hi)
    simp

#print axioms coveragePaid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
