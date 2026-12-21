import Uniform2754LateWeightedPool

/-! Factor the counted and inactive lane charges out of each transition. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


def phi (r : Row) (t : ℕ) (L : ℚ) := if t < r.start then L else 1
def delta (r : Row) (t : ℕ) (U L : ℚ) := if t < r.start then L else U

def entry (r : Row) (t : ℕ) (s : State) (U L : ℚ) :=
  if t ≤ r.start then L^(s.count-s.busy) else U^s.count * L^s.group

def stamp (r : Row) (t : ℕ) (s : State) (U L : ℚ) :=
  (if t < r.start then 1 else U^s.count) * L^(inactive r t s)

variable {s : State} {r : Row} {t : ℕ} {U L : ℚ} {w : Move}

theorem scale_eq (hl : 1 ≤ L) (a : Bool) :
    scaling r t U L a = delta r t U L ^ a.toNat / phi r t L := by
  have ne : L ≠ 0 := by linarith
  by_cases h : t < r.start <;> cases a <;> simp [scaling,delta,phi,h,ne]

theorem phi_pos (hl : 1 ≤ L) : 0 < phi r t L := by unfold phi; split <;> linarith

theorem entry_reset (u : State) :
    stamp r t (u.reset r t) U L = entry r t u U L *
      (if t = r.start then U^u.busy else 1) := by
  rcases lt_trichotomy t r.start with e|e|e
  · simp [stamp,entry,inactive,State.reset,e,e.ne,e.le]
  · simp [stamp,entry,inactive,State.reset,e,mul_comm]
  · simp [stamp,entry,inactive,State.reset,not_lt.mpr e.le,e.ne',not_le.mpr e]

theorem bare_entry (hl : 1 ≤ L) (h : Room r s) (g : Reach r t s w)
    {base used : ℕ} (le : base ≤ s.busy)
    (eq : w.center + 2*w.pending.toNat = base + used) :
    entry r (t+1) (bare r t s w) U L =
      stamp r t s U L * phi r t L ^ (s.busy-base) *
        (delta r t U L ^ w.added / phi r t L ^ used) := by
  have a := h.enough
  have b := (g.fit h).1
  by_cases e : t < r.start
  · have pos : 0 < L := by linarith
    change base ≤ s.center + 2*s.pending.toNat at le
    unfold State.busy at a
    simp only [entry,stamp,phi,delta,inactive,if_pos e,if_pos (show t+1 ≤ r.start by omega),
      one_mul,bare,State.busy]
    rw [←mul_div_assoc,eq_div_iff (by positivity),←pow_add,←pow_add,←pow_add]
    congr 1
    omega
  · simp only [entry,stamp,phi,delta,inactive,if_neg e,if_neg (show ¬t+1 ≤ r.start by omega),
      one_pow,mul_one,div_one,bare,pow_add]
    ring

#print axioms bare_entry
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
