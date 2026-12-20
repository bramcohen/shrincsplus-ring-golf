import Uniform2754HighSourceOrderedEventOrdProbeMask

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (a : ℕ) (pat : Pat) (p : Phase) (S : Res) (z : ℚ)

/-- Off site, avoid entry and any selected resolution. On the front day
only entry is subtracted. -/
def stay (d : Fin 4) : ℚ :=
  let f := dailyRate k (a+d.val)
  1 - f * (if S d = true ∧ p ≠ some d then 3 else 1)

/-- n days left, starting away (false) or on site (true). -/
def probeValue : ℕ → Bool → ℚ
  | 0, c => z^c.toNat
  | n+1, c =>
    let d : Fin 4 := ⟨3-n,by omega⟩
    if c then (allowBit S d true * probeValue n false +
      allowBit S d (pat d) * probeValue n true)/2
    else stay k a p S d * probeValue n false + dailyRate k (a+d.val) * probeValue n true

theorem stay_plain (d : Fin 4) :
    let f := dailyRate k (a+d.val)
    (1-3*f) + 2*f*allowBit S d true = stay k a none S d := by
  cases e : S d <;> simp [allowBit,stay,e] <;> ring

theorem stay_front (d u : Fin 4) :
    let f := dailyRate k (a+d.val)
    (1-3*f) + 2*f*(if d = u then 1 else allowBit S d true) =
      stay k a (some u) S d := by
  by_cases h : d = u
  · subst u
    simp [stay]
    ring
  cases e : S d <;> simp [allowBit,stay,e,h,Ne.symm h] <;> ring

#print axioms stay_front
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
