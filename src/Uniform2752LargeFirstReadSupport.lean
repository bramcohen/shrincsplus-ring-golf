import Uniform2752LargeFirstReadAlignment

/-! Separate the fixed lengths of a history from the label tests.
In a block without a compulsory run the free fill contributes 16. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
open Finset Retained
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

theorem test_product {I : Type} [Fintype I] (P : I → Prop) [DecidablePred P]
    [Decidable (∀ i, P i)] (a : I → ℕ) :
    (∏ i, if P i then a i else 0) = if ∀ i, P i then ∏ i, a i else 0 := by
  by_cases h : ∀ i, P i
  · rw [if_pos h]
    exact prod_congr rfl fun i _ => if_pos (h i)
  rw [if_neg h]
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ i) (if_neg hi)

variable {q n c m : ℕ} {S : Miss} {f : Option (Fin 4)}

def wordPower (b : Retained.Bits) (a : Fin 5) (x : Draw n) : ℕ :=
  2^(readSet a.val (readEnd b a x.2)).card

def agrees (b : Retained.Bits) (a : Fin 5) (x : Draw n) (w : Retained.Bits) : Prop :=
  fitsRead (readSet a.val (readEnd b a x.2)) x.2 w

theorem agrees_cut (b : Retained.Bits) (a : Fin 5) (x : Draw n) (w : Retained.Bits) :
    agrees b a x w ↔ Cut b w a.val (readEnd b a x.2) := by
  have h := readEnd_cut b a x.2
  constructor
  · exact fun hw => h.preserve fun i hi => (hw i hi).symm
  intro hw
  unfold agrees fitsRead
  have hv := (cut_iff b x.2 h.1 h.2.1).mp h
  have hu := (cut_iff b w h.1 h.2.1).mp hw
  intro i hi
  exact (hv i hi).trans (hu i hi).symm

theorem word_tests {I : Type} [Fintype I] (b : Retained.Bits)
    (a : I → Fin 5) (x : I → Draw n) (w : I → Retained.Bits) :
    (∏ i, readCount b (a i) (x i) (w i)) =
      if ∀ i, agrees b (a i) (x i) (w i) then ∏ i, wordPower b (a i) (x i) else 0 := by
  have ht (i : I) : readCount b (a i) (x i) (w i) =
      if agrees b (a i) (x i) (w i) then wordPower b (a i) (x i) else 0 := by
    unfold agrees readCount wordPower
    by_cases h : fitsRead (readSet (a i).val (readEnd b (a i) (x i).2)) (x i).2 (w i) <;>
      simp only [h,if_true,if_false]
  simp_rw [ht]
  exact test_product (fun i => agrees b (a i) (x i) (w i)) (fun i => wordPower b (a i) (x i))

def bitsFactor (b : Retained.Bits) (x : Samples n S f c m) : ℕ :=
  (∏ i, wordPower b 0 (x.1 i)) *
    ((∏ i, wordPower b (x.2.1 i).1.val.succ (x.2.1 i).2) *
      (if f.isSome then ∏ i, wordPower b (f.getD 0).succ (x.2.2 i) else 16))

def recorded (b : Retained.Bits) (x : Samples n S f c m)
    (slot : Fin q → Fin 4) (dirs : Fin q → Retained.Bits)
    (g : Fin c → Fin q) (l : Fin m → Fin q) (w : Retained.Bits) : Prop :=
  (∀ i, (x.2.1 i).1.val = slot (l i)) ∧
  (∀ i, agrees b 0 (x.1 i) (dirs (g i))) ∧
  (∀ i, agrees b (x.2.1 i).1.val.succ (x.2.1 i).2 (dirs (l i))) ∧
  (f.isSome → ∀ i, agrees b (f.getD 0).succ (x.2.2 i) w)

theorem test_alignment (b : Retained.Bits) (x : Samples n S f c m)
    (slot : Fin q → Fin 4) (dirs : Fin q → Retained.Bits)
    (g : Fin c → Fin q) (l : Fin m → Fin q) (w : Retained.Bits) :
    readAlignment (f := f) b x slot dirs g l w =
      if recorded (f := f) b x slot dirs g l w then bitsFactor (f := f) b x else 0 := by
  have h₁ := word_tests b (fun _ => 0) x.1 (fun i => dirs (g i))
  have h₂ := word_tests b (fun i : Fin m => (x.2.1 i).1.val.succ)
    (fun i => (x.2.1 i).2) (fun i => dirs (l i))
  have h₃ := word_tests b (fun _ => (f.getD 0).succ) x.2.2 (fun _ => w)
  unfold readAlignment recorded bitsFactor forcedReads
  rw [h₁,h₂,h₃]
  by_cases a : f.isSome <;>
    simp only [a,Bool.false_eq_true,if_true,if_false,true_implies,false_implies,and_true,
      mul_ite,ite_mul,mul_zero,zero_mul,← ite_and] <;>
    apply if_congr _ rfl rfl <;> tauto

#print axioms agrees_cut
#print axioms test_alignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
