import Alias29Settled
import Uniform2754PairedLowReplace
import Alias29PairedSlices
import Alias29ContactsPairCapOne
import Alias29ContactsPairSmall2
import Alias29ContactsPairSmall3
import Alias29ContactsPairSmall4
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts PhysicalRanks Paths RateAudit Batch _root_.Alias29
open Paired.Capped Paired.RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

namespace JoinedPrices

def burst (q : ℕ) : ℕ :=
  8 + (if 26 ≤ q then 1 else 0) + (if 33 ≤ q then 1 else 0) +
    (if 47 ≤ q then 2 else 0)

def test (k : Fin 3) (q : ℕ) (seen : Bool) : Prop :=
  Tape.result registered (Event.width k) q (burst q) seen ≤
    proposed k.val q * (Event.width k)^q

def endpoints (k : Fin 3) : List ℕ :=
  if k = 0 then [29,31,35,43,54,68]
  else if k = 1 then [30,34,42,53,72]
  else [35,47,73]

theorem member (k : Fin 3) (q : ℕ) (t : Paired.tierAt k q = q) : q ∈ endpoints k := by
  unfold Paired.tierAt at t
  unfold endpoints
  split_ifs at * <;> simp only [List.mem_cons,List.not_mem_nil] <;> omega

theorem fromTest (k : Fin 3) (q : ℕ) (seen : Bool) (t : test k q seen) :
    Checked k q seen := resultChecked registered registered_ok q (burst q) k seen t

theorem fromSlices (k : Fin 3) (q : ℕ) (seen : Bool) {B : ℕ → Tape.Rates}
    (s : Slices registered (Event.width k) q (burst q) B)
    (t : Tape.start (Event.width k) q seen (B 0) ≤ proposed k.val q * (Event.width k)^q) :
    Checked k q seen := s.checked k seen registered_ok t

theorem fifth : Checked 0 5 false := by
  apply resultChecked registered registered_ok 5 8 0 false
  rw [←Tape.quickTotalEq]
  exact Tape.quick5W0

structure Remaining : Prop where
  rows : ∀ k (j : Fin 24), k ≠ 0 ∨ j.val ≠ 0 → Checked k (j.val+5) false
  peaks : ∀ k q, q ∈ endpoints k → Checked k q true

theorem ordinary (r : Remaining) (k : Fin 3) (i : Fin 28) :
    Checked k (i.val+1) false := by
  by_cases h : i.val < 4
  · have e : i.val+1 = 1 ∨ i.val+1 = 2 ∨ i.val+1 = 3 ∨ i.val+1 = 4 := by omega
    rcases e with e|e|e|e
    · rw [e]; exact singleChecked k
    · rw [e]; exact checkedSmall2 k
    · rw [e]; exact checkedSmall3 k
    · rw [e]; exact checkedSmall4 k
  let j : Fin 24 := ⟨i.val-4,by omega⟩
  rw [show i.val+1 = j.val+5 by dsimp [j]; omega]
  by_cases h0 : k = 0 ∧ j.val = 0
  · rw [h0.1,h0.2]; exact fifth
  exact r.rows k j (not_and_or.mp h0)

theorem high (r : Remaining) (k : Fin 3) (q : ℕ) (_ : 28 < q) (_ : q < edgeCut k)
    (t : Paired.tierAt k q = q) : Checked k q true :=
  r.peaks k q (member k q t)

theorem ledger (r : Remaining)
    (small : smallBill deepRate ≤ (3107961196:ℚ)/10^12)
    (large : largeBill (during deepRate) ≤
      (6572164349631448827:ℚ)/(4294967296000000*10^6)) :
    External.Ledger actualLaw largeLaw (regFee 2473 3318) (highFee 78 1531) :=
  residualLedger (lowCharge (ordinary r)) (small.trans (by decide +kernel))
    (largeCharge (high r)) (large.trans (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms ledger
end JoinedPrices
end
end Short2755.Primary.RootGame.Alias29.Reentry
