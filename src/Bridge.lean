import Amounts
import Schedule

namespace Short2755.Credit
open Assessment Coverage Windows ContactSchedule
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000

-- Weights must include all normalization, other route choices and conditioning.
-- A shared helper has one schedule even when it is used by two targets.
structure Ticket where
  t : ℕ → Bool
  z : ℕ → ℕ
  route : ∀ i, z (i+1) = (2*z i+(t i).toNat)%2049
  x : ℕ
  hx : x < 2049
  hz : z 0 < 2049
  gaps : List ℕ
  weight : ℚ
  nonneg : 0 ≤ weight

noncomputable def ring (b : Ticket) : ℚ :=
  b.weight * Nat.card (Words (contact b.z) b.z 0 b.x b.gaps)
def refCost (b : Ticket) : ℚ := b.weight * count 9 b.gaps
def discounted (b : Ticket) := refCost b / (2:ℚ)^gain b.gaps

theorem discount (b : Ticket) : ring b ≤ discounted b := by
  have h := bound b.t b.z 0 b.x b.gaps b.route b.hx b.hz
  have r : (2:ℚ)^gain b.gaps * count 11 b.gaps = count 9 b.gaps := by
    exact_mod_cast ratio b.gaps
  unfold discounted refCost ring
  rw [← r,le_div_iff₀ (by positivity)]
  calc
    _ ≤ b.weight * (count 11 b.gaps : ℚ) * 2^gain b.gaps := by
      have hn := b.nonneg
      gcongr
    _ = _ := by ring

theorem sumDiscount (xs : List Ticket) :
    (xs.map ring).sum ≤ (xs.map discounted).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs h => simpa only [List.map_cons,List.sum_cons] using add_le_add (discount x) h

-- The complement of the active band is priced separately. The residual
-- includes any excess there, all omitted events and any overlap cost.
structure Cover (price outside active retained : ℚ) where
  tickets : List Ticket
  residual : ℚ
  nonneg : 0 ≤ residual
  cover : price ≤ outside + (tickets.map ring).sum + residual
  room : (tickets.map discounted).sum + residual ≤ retained * active

theorem pay {p o a s : ℚ} (h : Cover p o a s) : p ≤ o + s*a := by
  have hd := sumDiscount h.tickets
  linarith only [h.cover,h.room,hd]

structure Ledger (stress : Bool) (w : Row) where
  r : Raw
  l : ℚ
  heavy : 0 ≤ (r.norm l).h ∧ (r.norm l).h ≤ (r.norm l).m
  high : (r.norm l).u ≤ (ceiling stress w).u
  fire : (r.norm l).f ≤ (ceiling stress w).f
  meanPay : Cover (r.norm l).m (part false w).m (part true w).m (factor stress)
  heavyPay : Cover (r.norm l).h (part false w).h (part true w).h (factor stress)
  offPay : Cover (r.norm l).v (part false w).v (part true w).v (factor stress ^ 2)
  lightPay : Cover (r.norm l).l (part false w).l (part true w).l (factor stress ^ 2)
  path : acc*r.path Joint.D*2^127 ≤ acc*r.heavyM*2^127+l

def evidence {stress : Bool} {w : Row} (hw : w ∈ schedule stress) (a : Ledger stress w) :
    Evidence stress w where
  r := a.r
  l := a.l
  light := a.path
  fit := by
    obtain ⟨m,h,v,l⟩ := fits stress w hw
    exact ⟨a.heavy.1,a.heavy.2,(pay a.meanPay).trans m,(pay a.heavyPay).trans h,
      a.high,a.fire,(pay a.offPay).trans v,(pay a.lightPay).trans l⟩

theorem fromSchedules (stress : Bool) (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (inputs : ∀ w ∈ schedule stress, Ledger stress w)
    (rates : ∀ w (hw : w ∈ schedule stress), w.lo ≤ q → q ≤ w.hi →
      (inputs w hw).r.muLo ≤ (pricedRaw (evidence hw (inputs w hw))).muLo →
      priceOK w (pricedRaw (evidence hw (inputs w hw))) Joint.D →
      ∀ data : Second.Data, Moments stress data w →
      ∃ t e : ℚ, p ≤ combined q t e ∧
        t ≤ tier * (q * tape w) + 2/2^160 ∧ e ≤ q * early w) :
    p ≤ q / 2^127 :=
  windowBound stress q low high p (fun w hw => evidence hw (inputs w hw)) rates
#print axioms fromSchedules
end Short2755.Credit
