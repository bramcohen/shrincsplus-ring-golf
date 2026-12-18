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

theorem tape (μ : Law I) (ν : Law K) (v : J → I → ℚ) (r : Row) (hr : r ∈ tightTable)
    (tier : J → Fin 3) (s : K → Finset J) (w : K → ℚ) (f : Fin 3 → ℕ → ℚ)
    (weights : ∀ k, Zm ≤ w k ∧ w k ≤ Z)
    (counts : ∀ k (t : Fin 3), npos t ≤ count tier (s k) t + missing t ∧ count tier (s k) t ≤ npos t)
    (hf : ∀ t, Good (f t)) (ρ : K → Law J)
    (live : ∀ k j, j ∈ s k → (ρ k).wt j = rate (w k) (tier j))
    (marginal : ∀ j, μ.ev (v j) = ν.ev fun k => roll (ρ k)
      (fun t => masked tier s f k j (t j)) (2^40+r.cap) (fun _ => 0))
    (binary : ∀ j l, j ≠ l → μ.ev (fun i => v j i * v l i) ≤
      ν.ev (fun k => roll (ρ k) (fun t => masked tier s f k j (t j)*masked tier s f k l (t l))
        (2^40+r.cap) (fun _ => 0))) :
    pairs μ v ≤ (1+1/10^6)*(μ.ev (sumAt v))^2 := by
  apply rows μ ν v r hr tier s w f weights counts hf
  · unfold sumAt total
    rw [interchange,interchange]
    refine sum_congr rfl fun j _ => (marginal j).trans ?_
    congr 1
    funext k
    rw [first]
    by_cases hj : j ∈ s k
    · rw [live k j hj]
    · simp [masked,hj,empty]
  · intro j l h
    refine (binary j l h).trans (mono ν fun k => ?_)
    rw [second _ _ _ h]
    by_cases hj : j ∈ s k
    · by_cases hl : l ∈ s k
      · rw [live k j hj,live k l hl]
      · simp [masked,hl,jointEmptyR]
    · simp [masked,hj,jointEmptyL]
#print axioms tape
end
end Short2755.Primary.RootGame.Distinct
