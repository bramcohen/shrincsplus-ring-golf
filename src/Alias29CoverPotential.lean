import Alias29CoverTrail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover.Band
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {α : Type} {D : Band α} {N : ℤ} {P : ℤ → ℕ} {level : α → ℕ}
structure Potential (D : Band α) (N : ℤ) (P : ℤ → ℕ) (level : α → ℕ) : Prop where
  zero : P 0 = 0
  step : ∀ x, D.allowed x → ∀ r w, D.left x ≤ r → r < w → w ≤ D.right x →
    P (D.right x) ≤ P r + 1 ∧ P (N-D.left x) ≤ P (N-w)+1 ∧
    level x+1 ≤ P r + P (N-w)
variable (a : Potential D N P level)
include a
theorem suffix {l r : ℤ} {xs : List α} (p : D.Trail 0 N l r xs) (h : l < r) :
    ∃ w, l < w ∧ w ≤ r ∧ P (N-w) ≤ xs.length := by
  induction p with
  | done => exact ⟨N,h,le_rfl,by simp [a.zero]⟩
  | @take l r x xs u v t ih =>
    obtain ⟨w,hw,he,hp⟩ := ih (by simpa using u.2.2)
    have step := (a.step x u.1 r w (by simpa using u.2.1) (by simpa using hw) he).2.1
    exact ⟨D.left x,v,by simpa using u.2.1,by rw [List.length_cons];omega⟩
theorem depth {l r : ℤ} {xs : List α} (p : D.Trail 0 N l r xs)
    (x : α) (h : x ∈ xs) : level x+2 ≤ P r + xs.length := by
  induction p with
  | done => simp at h
  | @take l r y ys u v t ih =>
    obtain ⟨w,hw,he,hp⟩ := suffix a t (by simpa using u.2.2)
    obtain ⟨b,_,c⟩ := a.step y u.1 r w (by simpa using u.2.1) (by simpa using hw) he
    rw [List.length_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    have := ih h
    omega
#print axioms depth
end Short2755.Primary.RootGame.Alias29.Reentry.Cover.Band

-- rss41003
