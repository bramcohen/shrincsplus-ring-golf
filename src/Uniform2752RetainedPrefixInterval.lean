import Uniform2752RetainedPrefixSchedule

/-! The interval includes its diverging bit. Requests for a
position alone are empty intervals. The price separates the
deterministic bit factor from the position numerator. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Contacts Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

structure Interval where
  start : ℕ
  src : ℕ
  finish : ℕ
  dst : ℕ
  continued : Bool

namespace Interval

variable (p : Interval)

def compatible (d : Last) : Prop :=
  if p.continued then d = .released p.start p.src else earlier p.start d

def rate (u w : ℕ) (d : Last) : ℚ :=
  (if p.continued then 1 else numerator u w p.start p.src d / 2048) /
    2^(p.finish-p.start)

variable {u : ℕ} (hw : u ≤ 2049)

def observes (E : Finset (Tape45 u)) :=
  Visit hw E p.start p.finish p.src p.dst

theorem pay {L : Type} (o : Fin u) (B : Finset L)
    {l : L} {d : Last} {E F : Finset (Tape45 u)} {M : ℚ}
    (agree : p.compatible d) (sub : F ⊆ E) (obs : p.observes hw F)
    (old : tapeBound hw o B l d E M) :
    tapeBound hw o B l (.released p.finish p.dst) F (M * p.rate u o.val d) := by
  unfold compatible at agree
  unfold rate
  split at agree
  next h =>
    rw [if_pos h]
    subst d
    exact extend_run hw o B sub obs old
  next h =>
    rw [if_neg h]
    exact next_position hw o B sub obs agree old

end Interval

variable {I X : Type} {q u : ℕ} (o : Fin u) (B : Finset (Fin q))
    (p : X → Interval) (pick : X → I → Fin q)
    (base : X → ℚ) (extra : X → X → ℚ)
    (pos : ∀ x, 0 ≤ base x) (nn : ∀ x y, 0 ≤ extra x y)

def prior (s : Ledger I (Fin q) X) :=
  release (fun x => (p x).finish) (fun x => (p x).dst) (initial o B) s

def residual (x : X) (s : Ledger I (Fin q) X) (l : Fin q) :=
  if l ∈ s.2.image (pick x) then
    max 0 ((p x).rate u o.val (prior o B p s l) - (s.1.val l).elim 0 (extra x))
  else 0

def ask (pos : ∀ x, 0 ≤ base x) (nn : ∀ x y, 0 ≤ extra x y) (x : X) :
    Request I (Fin q) X where
  key := x
  pick := pick x
  base := base x
  extra := extra x
  localFee := residual o B p pick extra x
  pos := pos x
  he := nn x
  hb s l := by unfold residual; split; exact le_max_left _ _; exact le_rfl

include pos nn in
theorem quote_rate (x : X) (s : Ledger I (Fin q) X) (i : I) (hi : i ∈ s.2) :
    (p x).rate u o.val (prior o B p s (pick x i)) ≤
      quoted (ask o B p pick base extra pos nn x) s (pick x i) := by
  unfold quoted
  simp only [ask,residual,if_pos (mem_image_of_mem (pick x) hi)]
  exact sub_le_iff_le_add.mp (le_max_right _ _)

#print axioms Interval.pay
#print axioms quote_rate
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
