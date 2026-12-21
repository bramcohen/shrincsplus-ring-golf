import Uniform2754IncompleteD1PinCost
import Uniform2754LatePrefixBox

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix

variable {n j t : ℕ} {k : Fin 3} {x : Ticket} {H : Conditions n}
variable {i o : Fin n} {G : Ticket → Prop} {a : ℚ}

def replaceLane (H : Conditions n) (i : Fin n) (G : Ticket → Prop) :=
  fun b => if b = i then G else H b

theorem replaceWeight (P : Ticket → Prop)
    (h : probability G ≤ probability (H i) * a) :
    weight P (replaceLane H i G) ≤ weight P H * a := by
  rw [weight,weight,historyProb,historyProb,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (probNN _)
  rw [←prod_erase_mul _ _ (mem_univ i),
    ←prod_erase_mul univ (fun b => probability (H b)) (mem_univ i)]
  have same :
      ∏ b ∈ univ.erase i, probability (replaceLane H i G b) =
        ∏ b ∈ univ.erase i, probability (H b) := by
    apply prod_congr rfl
    intro b hb
    rw [replaceLane,if_neg (mem_erase.mp hb).1]
  rw [same,mul_assoc,replaceLane,if_pos rfl]
  exact mul_le_mul_of_nonneg_left h (prod_nonneg fun _ _ => probNN _)

theorem replaceHit {y : Fin n → Ticket} (hit : history H y) (ok : G (y i)) :
    history (replaceLane H i G) y := by
  intro b
  by_cases eq : b = i
  · subst b
    simpa only [replaceLane,if_true] using ok
  rw [replaceLane,if_neg eq]
  exact hit b

def directLanes (k : Fin 3) (x : Ticket) (H : Conditions n) (i : Fin n)
    (t : ℕ) (visit far : Bool) := replaceLane H i (directPin k x (H i) t visit far)

theorem directWeight (P : Ticket → Prop) {r fee : ℕ} (h : Dormant k x j (H i) r fee)
    (time : r ≤ t) (le : t ≤ j) (hi : t ≤ 44) (visit far : Bool) :
    weight P (directLanes k x H i t visit far) ≤ weight P H *
      (fee * rate k t (if far then .alternate else .center) (r == 0) * (1/2)) := by
  apply replaceWeight
  simpa only [mul_assoc] using directPin_price h time le hi visit far

def doubleLanes (k : Fin 3) (x : Ticket) (H : Conditions n) (i o : Fin n)
    (t : ℕ) :=
  let w := Event.path k x
  let A := replaceLane H i (pin k (t+1) (H i) (pairSite w t (w.dir t)))
  replaceLane A o (pin k (t+1) (H o) (pairSite w t (!(w.dir t))))

theorem doubleWeight (P : Ticket → Prop) {r s fee cost : ℕ} (ne : i ≠ o)
    (l : Dormant k x j (H i) r fee) (h : Dormant k x j (H o) s cost)
    (time : r ≤ t) (time' : s ≤ t) (le : t < j) (hi : t < 44) :
    weight P (doubleLanes k x H i o t) ≤ weight P H *
      (fee * rate k (t+1) .alternate (r == 0)) * (cost * rate k (t+1) .outer (s == 0)) := by
  let w := Event.path k x
  have first := pairPin_price l time le hi (w.dir t)
  have second := pairPin_price h time' le hi (!(w.dir t))
  have diff : (!(w.dir t)) ≠ w.dir t := by cases w.dir t <;> decide
  simp only [pairGoal,show Event.path k x = w from rfl,if_true,diff,if_false] at first second
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (replaceWeight P first)
    (show 0 ≤ (cost : ℚ) * rate k (t+1) .outer (s == 0) by unfold rate; positivity))
  apply replaceWeight
  rw [replaceLane,if_neg ne.symm]
  exact second

#print axioms directWeight
#print axioms doubleWeight
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
