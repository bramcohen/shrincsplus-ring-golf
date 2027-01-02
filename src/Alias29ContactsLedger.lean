import Alias29ContactsFirstAll
import Alias29ContactsGrid
import Alias29ExternalLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
section
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
def above (k : Fin 3) (n : ℕ) (a : Bucket n) :=
  if 28 < n then External.regular k n a else 0
theorem abovePos (k : Fin 3) (n : ℕ) (a : Bucket n) : 0 ≤ above k n a := by
  unfold above
  split
  · exact allPos k a
  exact le_rfl
theorem rangeCover (k : Fin 3) (n : ℕ) (a : Bucket n) :
    External.regular k n a = actualLaw.score k n a + above k n a := by
  change _ = low k n a + above k n a
  by_cases h : 28 < n
  · simp [low,above,h,not_le.mpr h]
  cases n with
  | zero => simp [low,above,noneRegular]
  | succ n => simp [low,above,h,le_of_not_gt h]

theorem regularCap (k : Fin 3) (n : ℕ) (a : Bucket n) : External.regular k n a ≤ Load.unitCap k := by
  unfold External.regular External.amount
  apply mul_le_of_le_one_right (Load.capPos k)
  refine le_trans (avgMono (g:=fun _ : Ticket => (1:ℚ)) ?_) (avgConst 1).le
  intro x
  split <;> norm_num

def aboveLaw {c : Load.Charges}
    (high : ∀ k n, 28 < n → n ≤ 98 → avg (External.regular k n) ≤ c.f k n)
    (tail : ∀ k n, 98 < n → Load.unitCap k ≤ c.f k n) : Load.HighLaw c where
  score := above
  localBound k n := by
    change avg (above k n) ≤ c.f k n
    by_cases h : 28 < n
    · have e : above k n = External.regular k n := funext fun _ => if_pos h
      rw [e]
      by_cases u : n ≤ 98
      · exact high k n h u
      exact (avgMono (regularCap k n)).trans ((avgConst _).le.trans (tail k n (not_le.mp u)))
    have e : above k n = fun _ => 0 := funext fun _ => if_neg h
    rw [e,avgConst]
    exact c.nn k n
#print axioms aboveLaw
end

open Finset Contacts Paths Batch
open scoped Classical
def actualHeavy : Load.Charges where
  f k n := avg (above k n)
  nn k n := div_nonneg (sum_nonneg (fun a _ => abovePos k n a)) (by positivity)
  low k n hn := by
    change avg (above k n) = 0
    rw [show above k n = fun _ => 0 from funext (fun _ => if_neg (not_lt.mpr hn)),avgConst]
  high k n hn := by
    change avg (above k n) ≤ Load.unitCap k
    rw [show above k n = External.regular k n from funext (fun _ => if_pos (by omega : 28 < n))]
    exact (avgMono (regularCap k n)).trans (avgConst _).le
def largeLaw : Load.HighLaw actualHeavy where
  score := above
  localBound _ _ := le_rfl

theorem assemble {P : Plan} (cert : Certified P) {a d : ℚ}
    (pool : a+d ≤ 22400) (hd : d ≤ 3200)
    (mean : tableCost repairRate + tableCost (quoteFirst P) ≤ 40000/10^6)
    (reg : tableCost repairRate + tableCost (quoteOwners P) + External.reserve ≤ a/10^6)
    (high : actualHeavy.pooledCost + 2/10^16 ≤ d/10^6) :
    External.Ledger actualLaw largeLaw a d where
  pool := pool
  hd := hd
  mean := (tableFirst cert).trans mean
  reg := (add_le_add (tableDirect cert) le_rfl).trans reg
  hc := high
  nx := lowPos
  ny := abovePos
  localPrice k n b := (rangeCover k n b).le

#print axioms assemble
end
end Short2755.Primary.RootGame.Alias29.Reentry
