import Uniform2754HighSourceOrbitRelay
import Alias29PinWidePart
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
open Finset Contacts Cover PhysicalRanks Paired Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

def allowance (q z t : ℕ) :=
  if t ≤ 34 then (Wave.residual q z t 11 1024+1)/2 else Wave.residual q z t 10 512

def goal (q z s : ℕ) (d : Fin 4) (n : ℕ) :=
  let J := depth s d n
  let step := 2^(9-J)
  512-allowance q z (s+d.val+1)-step*q-(2^(d.val+1)-step)*n

theorem goalEq (q z s : ℕ) (d : Fin 4) (n : ℕ) :
    goal q z s d n = invoice q z s d n := by
  unfold goal invoice demand allowance
  dsimp only
  split <;> simp [Wave.longGoal,Wave.threshold,mul_comm]

variable {I : Type} [Fintype I] [DecidableEq I] {a : I → Path} {w : Path}
    {R : Ranks I} {s q z : ℕ} {d : Fin 4}

theorem physical (hs : s+4 ≤ 36) (hq : Fintype.card I ≤ q) (v : Wave.valid q z)
    (e : Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)))
    (free : ¬covered w a R (s+d.val))
    (A : Finset I) (paid : ∀ i ∈ A,exposed (a i) w s d)
    (positive : 0 < goal q z s d A.card) :
    ∃ V t,Disjoint A V ∧ Part s q z d A.card V t ∧
      (∀ i ∈ V,(t i).keeps s (a i) w) ∧
      1 ≤ ∑ i∈V,min 1 (((t i).credit (depth s d A.card):ℚ)/goal q z s d A.card) := by
  obtain ⟨V,t,dis,h,keeps⟩ := selectPart hs hq v e free A paid
  refine ⟨V,t,dis,h,keeps,?_⟩
  apply Reentry.Partial.Flex.Wide.Selection.fractional
  · exact_mod_cast positive
  · exact fun _ _ => by positivity
  rw [goalEq]
  have b : invoice q z s d A.card ≤ ∑ i∈V,(t i).credit (depth s d A.card) := h.1
  exact_mod_cast b
#print axioms goalEq
#print axioms physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
