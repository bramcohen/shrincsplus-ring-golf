import Uniform2754ChainRepairLedger
import Uniform2754ChainRepairLinked
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
variable {q z : ℕ} {E : ℕ → ℕ → ℚ} {t : Tape} {v : DrawRanks n}
    {U : Finset (Fin n)} {c : Roles n}

def row32 (q z : ℕ) (E : ℕ → ℕ → ℚ) (c : Roles n) (v : DrawRanks n)
    (a : Fin n → Credit) (K : Option (Finset (Fin n))) :=
  ∑ r∈(menu q z 32 v c.D c.ys.2).filter (fun r => ∀ k,K=some k → k=first r),
    endPayment c.T (final r) (billStep 32 a r c.ys.2) E

def rowCharge (q z B : ℕ) (E : ℕ → ℕ → ℚ) (c : Roles n) (v : DrawRanks n) :=
  if B=28 then
    ∑ p∈(menu q z 28 v c.A c.ys.1).filter (fun p => ∀ k,(none : Option (Finset (Fin n)))=some k → k=first p),
      row32 q z E c v (billStep 28 (blankBill n) p c.ys.1) (some (final p))
  else if c.A=∅ ∧ c.ys.1=[] then row32 q z E c v (blankBill n) none else 0

theorem engine (h : B≤44) (k : correct n E) (a : c.support=U) :
    both q z B v t c (pool B U) (finalRate B c.T v t) ≤ rowCharge q z B E c v := by
  unfold both rowCharge sumGate row32
  split
  · refine sum_le_sum fun p hp => sum_le_sum fun r hr => ?_
    exact twoPrice h k a (mem_filter.mp (mem_filter.mp hp).1).1
      (mem_filter.mp (mem_filter.mp hr).1).1 ((mem_filter.mp hr).2 _ rfl)
  split
  · rename_i m
    exact sum_le_sum fun r hr => onePrice h k a m (mem_filter.mp (mem_filter.mp hr).1).1
  exact le_rfl

theorem rowsBound (h : B≤44) (k : correct n E) (a : c.support=U) :
    avg (fun v => pass28 q z B v t c (pool B U)) ≤ avg (rowCharge q z B E c) := by
  rw [averageEarlier c.T]
  apply avgMono;intro v
  let m := fun (R : Paired.Ranks ↥c.T) D j => renewCount B D c.T j (switchRanks c.T v R) t
  have e (R : Paired.Ranks ↥c.T) :
      pass28 q z B (switchRanks c.T v R) t c (pool B U)=both q z B v t c (pool B U) (m R) :=
    bothSwitch R q z B v t c (pool B U) (m R)
  simp_rw [e]
  rw [bothAverage m]
  exact engine h k a

def scalar (q z n B : ℕ) (C : ℕ → ℚ) (E : ℕ → ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ R : Finset (Roles n),(∀ c∈R,c.support=U) →
    (∑ c∈R,avg (rowCharge q z B E c) * c.fee q z B)/(2^46:ℚ)^n ≤ C U.card * U.card.factorial

theorem scalarCeiling {C : ℕ → ℚ} (l : B=28 ∨ B=32) (m : correct n E)
    (u : scalar q z n B C E) : Plan.repairedCeiling q z n k B C := by
  apply stagedCeiling l
  intro U R h
  refine le_trans ?_ (u U R h)
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun c j => mul_le_mul_of_nonneg_right ?_ (c.nonneg _ _ _)
  rw [avgSwap,←avgConst (A:=Tape) (avg (rowCharge q z B E c))]
  exact avgMono fun _ => rowsBound (by omega) m (h c j)
#print axioms scalarCeiling
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

