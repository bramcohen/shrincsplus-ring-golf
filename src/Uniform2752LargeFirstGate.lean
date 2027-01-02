import Uniform2752LargeFirstHistory

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {S U : Type} [Fintype U]

def within {n : ℕ} (allow : Fin n → S → S → U → Prop) (s : Fin (n+1) → S)
    (u : Fin n → U) := ∀ z, allow z (s z.castSucc) (s z.succ) (u z)

/-- Compare any two lists of refined transitions along one trajectory.
A failed local test kills the whole ordinary or single-change path. -/
theorem filter_paths (g : S → ℚ) {n : ℕ} (B : Fin n → Pieces S U)
    (lo hi : Bool) (allow : Fin n → S → S → U → Prop)
    (x : ∀ z i j u, (B z).x lo i j u = if allow z i j u then (B z).x hi i j u else 0)
    (y : ∀ z i j u, (B z).y lo i j u = if allow z i j u then (B z).y hi i j u else 0)
    (s : Fin (n+1) → S) (u : Fin n → U) :
    let t := fun z : Fin n => s z.succ
    (plainPath lo g B (s 0) t u = if within allow s u then plainPath hi g B (s 0) t u else 0) ∧
    (changedPath lo g B (s 0) t u = if within allow s u then changedPath hi g B (s 0) t u else 0) := by
  induction n with
  | zero => simp [within,plainPath,changedPath]
  | succ n ih =>
    have rest := ih (fun z => B z.succ) (fun z => allow z.succ)
      (fun z => x z.succ) (fun z => y z.succ) (fun z => s z.succ) (fun z => u z.succ)
    have cut : within allow s u ↔ allow 0 (s 0) (s 1) (u 0) ∧
        within (fun z : Fin n => allow z.succ) (fun z => s z.succ) (fun z => u z.succ) :=
      Fin.forall_fin_succ
    dsimp only at rest ⊢
    simp only [plainPath,changedPath,x 0,y 0,rest.1,rest.2,cut]
    split_ifs <;> simp_all

theorem filter_cost (v g : S → ℚ) (normal : ℚ) {n : ℕ} (B : Fin n → Pieces S U)
    (lo hi : Bool) (allow : Fin n → S → S → U → Prop)
    (x : ∀ z i j u, (B z).x lo i j u = if allow z i j u then (B z).x hi i j u else 0)
    (y : ∀ z i j u, (B z).y lo i j u = if allow z i j u then (B z).y hi i j u else 0)
    (s : Fin (n+1) → S) (u : Fin n → U) :
    historyCost lo v g normal B s u =
      if within allow s u then historyCost hi v g normal B s u else 0 := by
  obtain ⟨a,c⟩ := filter_paths g B lo hi allow x y s u
  unfold historyCost
  rw [a,c]
  split <;> simp

theorem cut_diff (P Q : Prop) (first : Bool) (a b : ℚ)
    (lo : b = if Q then a else 0) (hi : a = if P then a else 0) :
    a - (if first then 0 else b) =
      if P ∧ (first = true ∨ ¬Q) then a else 0 := by
  by_cases hp : P
  · cases first <;> by_cases hq : Q <;> simp [hp,hq,lo]
  · simp only [hp,if_false] at hi
    simp [lo,hi]

#print axioms filter_cost
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
