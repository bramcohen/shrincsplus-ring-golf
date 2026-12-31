import RootDistinctRows
namespace Short2755.Primary.RootGame.Distinct
open Windows RateAudit Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
noncomputable section
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]
def tick (c : J → ℕ) (j l : J) := if j = l then c l + 1 else c l
def roll (ρ : Law J) (f : (J → ℕ) → ℚ) : ℕ → (J → ℕ) → ℚ
 | 0,c => f c
 | n+1,c => ρ.ev fun j => roll ρ f n (tick c j)
theorem atom (ρ : Law J) (j : J) (a : ℚ) :
  ρ.ev (fun k => if k = j then a else 0) = ρ.wt j*a := by
 simp [Law.ev]
theorem first (ρ : Law J) (j : J) (f : ℕ → ℚ) (n : ℕ) (c : J → ℕ) :
    roll ρ (fun t => f (t j)) n c = single (ρ.wt j) f n (c j) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [roll,single]
    simp only [ih]
    let a := single (ρ.wt j) f n (c j)
    let b := single (ρ.wt j) f n (c j + 1)
    have e : (fun k => single (ρ.wt j) f n (tick c k j)) =
        (fun k => a + if k = j then b-a else 0) := by
      funext k
      by_cases h : k = j <;> simp [tick,h,a,b]
    rw [e,add,const,atom]
    unfold a b
    ring
theorem second (ρ : Law J) (j l : J) (h : j ≠ l) (f g : ℕ → ℚ) (n : ℕ) (c : J → ℕ) :
    roll ρ (fun t => f (t j)*g (t l)) n c = joint (ρ.wt j) (ρ.wt l) f g n (c j) (c l) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [roll,joint]
    simp only [ih]
    let z := joint (ρ.wt j) (ρ.wt l) f g n
    let a := z (c j) (c l)
    let b := z (c j+1) (c l)
    let d := z (c j) (c l+1)
    have e : (fun k => z (tick c k j) (tick c k l)) =
        (fun k => a + (if k = j then b-a else 0) + (if k = l then d-a else 0)) := by
      funext k
      by_cases x : k = j
      · simp [tick,x,h,a,b]
      by_cases y : k = l <;> simp [tick,x,y,h.symm,a,d]
    rw [e,add,add,const,atom,atom]
    unfold a b d z
    ring
#print axioms first
#print axioms second
theorem jointEmptyL (p q : ℚ) (g : ℕ → ℚ) (n i j : ℕ) :
  joint p q (fun _ => 0) g n i j = 0 := by
 induction n generalizing i j with
 | zero => simp [joint]
 | succ n ih => simp [joint,ih]
theorem jointEmptyR (p q : ℚ) (g : ℕ → ℚ) (n i j : ℕ) :
  joint p q g (fun _ => 0) n i j = 0 := by
 induction n generalizing i j with
 | zero => simp [joint]
 | succ n ih => simp [joint,ih]
end
end Short2755.Primary.RootGame.Distinct
