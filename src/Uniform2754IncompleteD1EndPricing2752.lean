import Uniform2754IncompleteEndFold

/-! End vectors shared across exponent bands. See docs/reduction/D1EndBands2752.md. -/
namespace Uniform2754.IncompleteRows.EndBands2752
open Finset BlockFold IncompleteWord IncompleteEndFold IncompleteLaw
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false

abbrev Prices := ℕ → ℚ≥0 × ℚ≥0

theorem lin_le {p q : ℚ≥0 × ℚ≥0} (h : p ≤ q) (x : ℚ≥0) (n : ℕ) :
    lin x p n ≤ lin x q n := by
  intro i j
  unfold lin
  split
  · have hl : p.1 ≤ q.1 := h.1
    have hr : p.2 ≤ q.2 := h.2
    gcongr
  exact le_rfl

theorem mul_le {p q x y : Poly} (h : p ≤ q) (k : x ≤ y) : pmul p x ≤ pmul q y := by
  intro i j
  exact sum_le_sum fun l _ => sum_le_sum fun r _ =>
    mul_le_mul' (h l r) (k (i-l) (j-r))

variable {p q : Prices}

theorem repair_le (h : p ≤ q) (rho : ℕ → ℚ≥0) (cap b m : ℕ) :
    repair rho p cap b m ≤ repair rho q cap b m := by
  unfold repair
  generalize ((List.range 4).filter fun j => m.testBit j) = xs
  induction xs with
  | nil => exact le_rfl
  | cons j js ih =>
    refine mul_le ?_ ih
    intro i k
    unfold spot
    split
    · exact lin_le (h _) _ _ _ _
    exact le_rfl

theorem fresh_le {x y : ℕ → ℚ≥0} (h : x ≤ y) (w : ℕ → ℚ≥0) (b : ℕ) (paid : Bool) :
    freshLaw w x b paid ≤ freshLaw w y b paid := by
  intro M s
  unfold freshLaw
  apply add_le_add
  · split
    · exact mul_le_mul' (h _) le_rfl
    exact le_rfl
  exact sum_le_sum fun _ _ => mul_le_mul' (h _) le_rfl

theorem push_le {A B : Law} {x y : Dist} (h : A ≤ B) (k : x ≤ y) (z : ℚ≥0) :
    push A 0 z x ≤ push B 0 z y := by
  intro M I
  unfold push
  refine sum_le_sum fun m _ => sum_le_sum fun n _ => sum_le_sum fun s _ => ?_
  split
  · exact mul_le_mul' (k _ _) (mul_le_mul' (h _ _) le_rfl)
  exact le_rfl

theorem dist_le {A B C D : Law} (h : A ≤ B) (k : C ≤ D) (w : ℕ → ℚ≥0)
    (x : ℚ≥0) (n m : ℕ) : endDist w x A C n m ≤ endDist w x B D n m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    intro M I R
    simp only [endDist, mpush]
    apply add_le_add
    · exact push_le h (fun i j => ih i j R) _ M I
    split
    · exact push_le k (fun i j => ih i j (R-1)) _ M I
    exact le_rfl

theorem table_le (h : p ≤ q) (b : ℕ) (paid : Bool) :
    tableOf spec32 p b paid ≤ tableOf spec32 q b paid := by
  intro k n m i r
  unfold tableOf
  exact sum_le_sum fun w _ =>
    dist_le (fresh_le (fun j => (h j).1) _ _ _) (fresh_le (fun j => (h j).2) _ _ _)
      (spec32.comp w) _ k n m i r

def block (rho : ℕ → ℚ≥0) (P : Prices) (i : ℕ) (guard paid : Bool) : WordBlock :=
  ⟨28,i,guard,P,rho,tableOf spec32 P i paid⟩

theorem word_le (h : p ≤ q) (rho : ℕ → ℚ≥0) (b : ℕ) (guard paid : Bool)
    (F : Vec End ℚ≥0) :
    Vle (wordKernel (block rho p b guard paid) F) (wordKernel (block rho q b guard paid) F) := by
  intro s
  simp only [wordKernel,block]
  refine sum_le_sum fun m _ => sum_le_sum fun n _ => sum_le_sum fun i _ =>
    sum_le_sum fun h1 _ => sum_le_sum fun r0 _ => sum_le_sum fun r1 _ => ?_
  have keep {P : Prop} [Decidable P] {x y : ℚ≥0} (le : x ≤ y) :
      (if P then x else 0) ≤ (if P then y else 0) := by
    split
    · exact le
    · exact le_rfl
  exact keep (mul_le_mul' (mul_le_mul' (table_le h b paid s.k n m i r0)
    (repair_le h rho 28 b m h1 r1)) le_rfl)

theorem pay_le (h : p ≤ q) (F : Vec End ℚ≥0) :
    Vle (payKernel 28 (p 0) F) (payKernel 28 (q 0) F) := by
  intro s
  unfold payKernel
  split
  · refine sum_le_sum fun k _ => sum_le_sum fun r _ => ?_
    split
    · exact mul_le_mul' (lin_le (h 0) _ _ _ _) le_rfl
    exact le_rfl
  exact le_rfl

variable (bill : ℕ → ℕ → ℚ≥0)

def seed (b : ℕ) (P : Prices) := guardSeed bill (P (44-b))

theorem seed_le (h : p ≤ q) (b : ℕ) : Vle (seed bill b p) (seed bill b q) := by
  intro s
  unfold seed guardSeed
  split
  · exact mul_le_mul' le_rfl (lin_le (h _) _ _ _ _)
  exact le_rfl

def stages (rho : ℕ → ℚ≥0) (b : ℕ) (P : Prices) :=
  if b = 36 then chain36 (block rho P 4 true false) (block rho P 0 false true)
  else chain40 (block rho P 0 true false) 28 (P 0)

theorem transfer (rho : ℕ → ℚ≥0) (b : ℕ) (h : p ≤ q) (G : Vec End ℚ≥0)
    (upper : Reach kernel (stages rho b q) (seed bill b q) G) :
    Reach kernel (stages rho b p) (seed bill b p) G := by
  have z := reach_mono_left kernel kernel_mono _ (seed_le bill h b) upper
  unfold stages at z ⊢
  split_ifs at z ⊢
  · obtain ⟨M,first,N,last,tail⟩ := z
    exact ⟨M, Vle_trans (word_le h rho 4 true false _) first, N,
      Vle_trans (word_le h rho 0 false true _) last, tail⟩
  obtain ⟨M,first,N,last,tail⟩ := z
  exact ⟨M, Vle_trans (word_le h rho 0 true false _) first, N,
    Vle_trans (pay_le h _) last, tail⟩

#print axioms lin_le
#print axioms mul_le
#print axioms repair_le
#print axioms fresh_le
#print axioms push_le
#print axioms dist_le
#print axioms table_le
#print axioms word_le
#print axioms pay_le
#print axioms seed_le
#print axioms transfer
end
end Uniform2754.IncompleteRows.EndBands2752
