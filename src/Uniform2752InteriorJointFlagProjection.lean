import Uniform2752InteriorBandFinishRate
import Uniform2752InteriorBandLagRows

/-! JointFlagProjection2752. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false
set_option maxHeartbeats 1500000
theorem lagProject (v : List (List Nat)) (s f g n : Nat) (lo : 9 ≤ n)
    (eq : f/2 = g/2 ∨ s = 44 ∧ f/4 = g/4) :
    lag v s (s/4) f n = lag v s (s/4) g n := by
  unfold lag
  split
  · rfl
  have bits (h : s/4-(s-n)/4 ≤ 3) :
      f / 2^(s/4-(s-n)/4-1) = g / 2^(s/4-(s-n)/4-1) := by
    have a : s/4-(s-n)/4-1 = 1 ∨ s/4-(s-n)/4-1 = 2 := by omega
    rcases a with a|a
    · rw [a,Nat.pow_one]
      omega
    · rw [a,show (2:Nat)^2 = 4 by decide]
      omega
  unfold take
  by_cases h : s/4-(s-n)/4 ≤ 3
  · simp only [bits h]
  · simp [h]

theorem incomingProject (v : List (List Nat)) (s f g : Nat) (z : Bool)
    (eq : f/2 = g/2 ∨ s = 44 ∧ f/4 = g/4) :
    incoming v s (s/4) f z = incoming v s (s/4) g z := by
  unfold incoming
  rw [lagProject v s f g 9 (by decide) eq]
  apply congrArg (List.cons _)
  exact List.map_congr_left fun i _ => lagProject v s f g (10+i) (by omega) eq
#print axioms lagProject
#print axioms incomingProject

theorem siteProject (K : Consts) (I : Inputs) (v : List (List ℕ)) (s f g : ℕ) (z : Bool)
    (eq : f/2 = g/2 ∨ s = 44 ∧ f/4 = g/4) :
    site K I v s (s/4) f z = site K I v s (s/4) g z := by
  have e := incomingProject v s f g z eq
  dsimp only [incoming,lag] at e
  dsimp only [site]
  rw [e]

variable {K : Consts} {P : Uniform2752InteriorBandPrice.Consts} {I : Inputs}
    {v : List (List ℕ)}

theorem Cert.arrivalRead (h : Cert K P I v) (f : Fin 8) (s : ℕ) (hs : s < 44) :
    ((rates K P I).arrivals.getD (f.val/2) []).getD s 0 =
      site K I v s (s/4) f.val false := by
  refine (h.arrival ⟨f.val/2,by omega⟩ s hs).trans ?_
  exact siteProject K I v s (2*(f.val/2)+1) f.val false (Or.inl (by omega))

theorem Cert.guardRead (h : Cert K P I v) (u : 0 < K.u) (f : Fin 8) :
    (site K I v 44 11 f.val true : ℚ) / K.u ≤
      ((rates K P I).guard.getD (f.val/4) 0 : ℚ) := by
  have e := siteProject K I v 44 f.val (4*(f.val/4)+3) true (Or.inr ⟨rfl,by omega⟩)
  change site K I v 44 11 f.val true = _ at e
  rw [e]
  exact h.terminal u ⟨f.val/4,by omega⟩

#print axioms siteProject
#print axioms Cert.arrivalRead
#print axioms Cert.guardRead
end Uniform2752InteriorBandRates
