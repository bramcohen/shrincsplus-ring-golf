import Uniform2754TransportExternal
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset Uniform2754.Calls
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 550

inductive Input (A : Type) where
  | done (v : A)
  | query (key : Cell) (early : Earlier key) (next : Answer → Input A)

namespace Input
variable {B : Type}
def eval (T : Table) : Input B → B
  | .done v => v
  | .query k _ follow => eval T (follow (T k))

theorem external (u : Input B) : External (fun T => eval T u) := by
  intro T U same
  induction u with
  | done => rfl
  | query k h follow ih =>
    simp only [eval,same k h,ih]
end Input

variable {K A B : Type} [DecidableEq K] (w : Layout K)
  (f g : Table → Base) (hf : External f) (hg : External g)
  (pre : Table → B) (hp : External pre)
  (d : B → Driver K A) (n : B → ℕ) (cur : B → Cursor K A)

def sample (T : Table) := (pre T,w.drive (f T) T (d (pre T)) (n (pre T)) (cur (pre T)))

include hf hg hp in
theorem exchanged (T : Table) :
    w.sample g pre d n cur (exchange f g hf hg T) = w.sample f pre d n cur T := by
  have h : pre (exchange f g hf hg T) = pre T := preserved hp (f T) (g T) T
  unfold sample
  rw [h,w.exchange_run f g hf hg]

include hf hg hp in
theorem same_mass (weight : B × Option (Cursor K A) → ℚ) :
    (∑ T, weight (w.sample f pre d n cur T)) =
    (∑ T, weight (w.sample g pre d n cur T)) := by
  apply Fintype.sum_equiv (exchange f g hf hg)
  intro T
  rw [w.exchanged f g hf hg pre hp]

theorem fixed_input (u : Input Base) (b : Base) (p : Input B)
    (weight : B × Option (Cursor K A) → ℚ) :
    (∑ T, weight (w.sample (fun t => Input.eval t u) (fun t => Input.eval t p) d n cur T)) =
    (∑ T, weight (w.sample (fun _ => b) (fun t => Input.eval t p) d n cur T)) :=
  w.same_mass _ _ u.external (fun _ _ _ => rfl) _ p.external d n cur weight

#print axioms fixed_input
end
end Uniform2754.Menu.Transport.QueueSite.Layout
