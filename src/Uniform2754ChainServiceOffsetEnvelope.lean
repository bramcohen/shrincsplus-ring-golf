import Uniform2754ChainServiceOffsetLines

/-! Offset version of `envelope` (CHECKLIST 1.3a, "Lean for the child repair"): the existing
`tangent` theorem already takes the offset function `k`; here the line check and the workload
use it.  The expected excess at node `i` is taken against `b + k (i+1)`, so the workload is
`workloadOff C m b k = ∑ s < C+C, excess m ((s+1)/2) (b + k (s+1))`.  At `k = 0` it is
`workload C m b`, and `envelope` is recovered. -/
section
namespace Uniform2753.Service.Fee
open ShrincsGolfCandidate.Match Finset BigOperators
open Alias29.SearchCost (S S_pos Pl Sq Ky grid grid_ok cost)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

def workloadOff (C m b : ℕ) (k : ℕ → ℕ) : ℝ :=
  ∑ s ∈ range (C+C), excess m ((s+1)/2) (b + k (s+1))

theorem workloadOff_zero (C m b : ℕ) : workloadOff C m b (fun _ => 0) = workload C m b := by
  unfold workloadOff workload
  simp

/-- The nodes `0` and `1` carry no offset (they are outside the grid, where `cost` is dropped). -/
theorem envelopeOff {C m T b : ℕ} (hc : 0 < C) (ht : 0 < T) [NeZero m]
    (l : Line) (pos : 0 < l.scale) (k : ℕ → ℕ) (hk : ∀ i, i < 2 → k i = 0) {z : ℝ} {zn : ℕ}
    (hz : 0 ≤ z) (hzn : z*S ≤ zn) {A B : List ℕ} (ha : C < A.length) (hb : C < B.length)
    (ok : l.checkOff m k 2 (grid Nat.mul zn C A B) = true) :
    (𝔼 h : Tape C (Fin m), cost z A B (reach h T)) ≤
    l.f ((m:ℝ) * (((T-1+b:ℕ):ℝ) + workloadOff C m b k)) := by
  let g := fun i => if 2 ≤ i then cost z A B i else 0
  have sp := S_pos
  have a := l.majorantOff pos m k (grid_ok Nat.mul hz hzn hc ha hb) ok
  have bound (i : ℕ) (hi : i ≤ C+C) : g i ≤ l.f ((pairs i : ℝ) - (m:ℝ) * (k i : ℝ)) := by
    unfold g
    split
    · exact a _ (by assumption) (by omega)
    · rename_i hlt
      rw [hk i (by omega), Nat.cast_zero, mul_zero, sub_zero]
      unfold Line.f
      positivity
  have e (h : Tape C (Fin m)) : cost z A B (reach h T) = g (reach h T) :=
    (if_pos (atleastTwo hc ht h)).symm
  simp_rw [e]
  unfold Line.f workloadOff
  refine tangent _ _ _ (by positivity) (by positivity) g same left right ht
    k (fun _ => by simp [left,right]) ?_ ?_
    (fun i => excess m ((i+1)/2) (b + k (i+1))) ?_
  · intro i hi; simpa [Line.f] using bound i hi
  · intro i hi
    simpa only [Fintype.card_fin,reach,arrival] using fairCell (R:=Fin m) T i hi
  · intro i hi
    simpa only [Fintype.card_fin,arrival] using (excessAt (R:=Fin m) i hi (b + k (i+1))).le

/-- At offset zero `envelopeOff` is the statement of `envelope`. -/
theorem envelope_of_off {C m T b : ℕ} (hc : 0 < C) (ht : 0 < T) [NeZero m]
    (l : Line) (pos : 0 < l.scale) {z : ℝ} {zn : ℕ} (hz : 0 ≤ z) (hzn : z*S ≤ zn)
    {A B : List ℕ} (ha : C < A.length) (hb : C < B.length)
    (ok : l.check (grid Nat.mul zn C A B) = true) :
    (𝔼 h : Tape C (Fin m), cost z A B (reach h T)) ≤
    l.f ((m:ℝ) * (((T-1+b:ℕ):ℝ) + workload C m b)) := by
  have h := envelopeOff (m := m) (T := T) (b := b) hc ht l pos (fun _ => 0) (fun _ _ => rfl) hz hzn
    ha hb (by rw [Line.checkOff_zero]; exact ok)
  rwa [workloadOff_zero] at h

#print axioms envelopeOff

end
end Uniform2753.Service.Fee
end
