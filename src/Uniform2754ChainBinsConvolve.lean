import Uniform2754ChainBinsCount
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory ChainBins.Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
variable {H : Type} [DecidableEq H]

theorem addCell (Q : H → Prop → ℚ) {I : Finset H} {j : H} (h : j ∉ I) (f : ℕ → ℚ) :
    census Q (insert j I) f =
      Q j False * census Q I f + Q j True * census Q I (fun x => f (x+1)) := by
  unfold census
  rw [sum_powerset_insert h,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro B hb
    have n : j ∉ B := fun hj => h (mem_powerset.mp hb hj)
    rw [prod_insert h]
    simp [n,mul_assoc]
  apply sum_congr rfl
  intro B hb
  have n : j ∉ B := fun hj => h (mem_powerset.mp hb hj)
  rw [prod_insert h,card_insert_of_notMem n,mul_assoc]
  have e : (∏ a ∈ I, Q a (a ∈ insert j B)) = ∏ a ∈ I, Q a (a ∈ B) := by
    apply prod_congr rfl
    intro a ha
    have : a ≠ j := fun t => h (t ▸ ha)
    simp [this]
  rw [e];simp

def conv (a b : ℚ) : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0,f => f
  | n+1,f => fun j => a*conv a b n f j + b*conv a b n f (j+1)

theorem slide (a b : ℚ) (n : ℕ) (f : ℕ → ℚ) (j : ℕ) :
    conv a b n (fun x => f (x+1)) j = conv a b n f (j+1) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [conv,ih]

def mix (a b c d : ℚ) (k m : ℕ) (f : ℕ → ℚ) (i : ℕ) :=
  conv a b k (conv c d m f) i

theorem addSecond (a b c d : ℚ) (k m : ℕ) (f : ℕ → ℚ) (i : ℕ) :
    mix a b c d k (m+1) f i =
     c * mix a b c d k m f i + d * mix a b c d k m f (i+1) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    unfold mix at *
    rw [conv]; dsimp only; rw [ih,ih,conv]; dsimp only
    ring

theorem counts (Q : H → Prop → ℚ) (C A : Finset H) (dis : Disjoint C A)
    (a b c d : ℚ)
    (first : ∀ j ∈ C, Q j False = a ∧ Q j True = b)
    (other : ∀ j ∈ A, Q j False = c ∧ Q j True = d)
    (quiet : ∀ j, j ∉ C → j ∉ A → Q j False = 1 ∧ Q j True = 0)
    (I : Finset H) (f : ℕ → ℚ) :
    census Q I f = mix a b c d (I ∩ C).card (I ∩ A).card f 0 := by
  induction I using Finset.induction_on generalizing f with
  | empty => simp [census,mix,conv]
  | @insert j I hj ih =>
    rw [addCell Q hj,ih,ih]
    have sh (k m : ℕ) : mix a b c d k m (fun x => f (x+1)) 0 = mix a b c d k m f 1 := by
      unfold mix
      rw [show conv c d m (fun x => f (x+1)) = fun x => conv c d m f (x+1) from
        funext (slide c d m f)]
      exact slide .. 
    rw [sh]
    have pos (S : Finset H) (h : j ∈ S) : (insert j I ∩ S).card = (I ∩ S).card+1 := by
      rw [insert_inter_of_mem h,card_insert_of_notMem (by simp [hj])]
    have neg (S : Finset H) (h : j ∉ S) : (insert j I ∩ S).card = (I ∩ S).card := by
      rw [insert_inter_of_notMem h]
    by_cases z : j ∈ C
    · have y := disjoint_left.mp dis z
      rw [(first j z).1,(first j z).2,pos C z,neg A y]
      rfl
    rw [neg C z]
    by_cases y : j ∈ A
    · rw [(other j y).1,(other j y).2,pos A y,addSecond]
    rw [(quiet j z y).1,(quiet j z y).2,neg A y,one_mul,zero_mul,add_zero]

#print axioms counts
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
