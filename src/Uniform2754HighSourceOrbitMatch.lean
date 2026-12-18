import Uniform2754HighSourceOrbitRouting
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

variable (k : Fin 3) (i : ℕ) {n : ℕ} (hn : 3 ≤ n) (hi : i<44)
structure Receipt (y : Ticket) where
  u : Joint.Query
  age : u.floorAge=0
  p : ℕ → ℚ
  nn : ∀ a,0 ≤ p a
  C : Programs (firstFrame k y i) k (i+1) u
  D : Bucket 3 → Demands u C n
  pos : ∀ x a d s e g j b,0 ≤ D x a d s e g j b
  budget : ∀ x,charged u p C (D x)
  cover : ∀ x s b,0 < due s k y i hn hi b x →
    ∃ v,routed s k y i hn hi u x b v ∧ availableRoutes s k y i u C (D x) x b v

theorem receiptAverage (y : Ticket) (R : Receipt k i hn hi y) :
    avg (folded k i hn hi y) ≤ incoming R.u R.p R.C := by
  rw [←balance]
  apply avgMono
  intro x
  exact receipt R.u R.p R.C (R.D x) (R.budget x) x R.age
    (fun s b => due s k y i hn hi b x)
    (fun s b => routeBound s k y i hn hi R.u R.C (R.D x) x b
      (fun a d e g j => R.pos x a d s e g j b) (R.cover x s b))

theorem selectedScore {h : ℕ} (hh : h≤11) (lo : 2≤h)
    (R : ∀ y,Receipt k i hn hi y) (P : Ticket → Joint.Grid)
    (continuations : ∀ y,controlled (R y).u (R y).C (P y)) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => (n.descFactorial 3:ℚ) * score (R y).u (R y).p (P y)) := by
  apply le_trans (physicalThree k i hn hi hh lo)
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro y
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (receiptAverage k i hn hi y (R y)).trans
    (calculation _ _ _ _ (R y).nn (continuations y))
#print axioms selectedScore
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
