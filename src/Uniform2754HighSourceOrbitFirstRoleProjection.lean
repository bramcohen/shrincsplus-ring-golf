import Uniform2754HighSourceOrbitFirstRoleCheckpoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 3600
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

variable {a m : ℕ} {H : Ticket → Prop}
def passed (k : Fin 3) (b : Bucket n) (H : Ticket → Prop) (a m : ℕ) (x : Ticket) :=
  H x ∧ ∀ u,a ≤ u → u  <  m → Event.valid k b x u

theorem passedExposed (b : Bucket n) (e : Exposed k a H) (lo : a  ≤  m) (hi : m ≤ 44) :
    Exposed k m (passed k b H a m) := by
  intro v hv p y bits u
  refine ⟨e v (lo.trans hv) p y bits u.1,?_⟩
  intro z l h
  have eq : Sibling (Event.path k (Wide.replace y v bits)) z=Sibling (Event.path k y) z := by
    unfold Sibling
    rw [Wide.start k y v bits (by omega : z ≤ v) (by omega)]
    exact congrArg (step _) (congrArg Bool.not (Wide.before y v bits (t:=z) (by omega) (by omega)))
  unfold Event.valid Valid GoodSend Event.digits
  rw [eq,Wide.ranks]
  exact u.2 z l h

def gateRate (n a t : ℕ) : ℚ := quoteSites n a t / 2^(min 11 (t+1-a))

inductive Route (n a : ℕ) : ℕ → ℚ → Prop
  | skip {m : ℕ} (h : a  ≤  m) : Route n a m 1
  | probe {i t : ℕ} {r : ℚ} (prev : Route n a i r) (l : a  ≤  i) (e : i ≤ t) (u : t < 44) :
      Route n a (t+1) (r*gateRate n i t)

theorem routeUpper (b : Bucket n) (e : Exposed k a H) (lo : 29  ≤  n) (hi : n ≤ 73)
    {r : ℚ} (h : Route n a m r) :
    probability (passed k b H a m)  ≤  probability H * r := by
  induction h with
  | skip => rw [mul_one];exact probMono fun _ z => z.1
  | @probe i t r prev l q ht ih =>
    have s := stepBound b (passedExposed b e l (by omega)) q ht lo hi
    refine le_trans (probMono ?_) (s.trans ?_)
    · intro x z
      exact ⟨⟨z.1,fun j u v => z.2 j u (by omega)⟩,z.2 t (by omega) (by omega)⟩
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ih (by positivity)

theorem projected (b : Bucket n) (e : Exposed k a H) (lo : 29  ≤  n) (hi : n ≤ 73)
    {r : ℚ} (h : Route n a m r) (start : a  ≤  m) {B : ℕ}
    (stop : m ≤ B) (bs : List Bool) (len : B+bs.length ≤ 46)
    (time : m ≤ 44) (y : Site) :
    atPin k (fun x => passed k b H a m x ∧ turns x B bs) B y  ≤ 
      probability H * r * (1/2^(min 11 (B-m))) / 2^bs.length := by
  have w := eachWord (c:=B) (passedExposed b e start time) y bs len
  have eq : atPin k (fun x => passed k b H a m x ∧ turns x B bs) B y =
      probability (word k (passed k b H a m) B y bs) := by
    unfold atPin
    congr 1
    funext x;rw [readWord];exact propext (by tauto)
  unfold multiplier at w
  rw [Nat.sub_eq_zero_of_le stop,pow_zero] at w
  rw [eq,le_div_iff₀ (by positivity)]
  exact w.trans (mul_le_mul_of_nonneg_right (routeUpper b e lo hi h) (by positivity))
#print axioms projected
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
