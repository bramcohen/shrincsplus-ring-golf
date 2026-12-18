import RootSize
import PairLaw
namespace Short2755.Primary.RootSize
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit.Ledger
open Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 12000
variable (i : Fin 31) (b : Fin (load i) → Front) (j : Fin 512)
def second (n : ℕ) := if n=2 then (4:ℚ)*2651667479/1020^4 else Cert.secondBound n
theorem bound (n : ℕ) (h : n ≤ 27) : law n (fun r => r^2) ≤ second n := by
  unfold second
  split
  · subst n; exact Cert.Pair.lawTwo.le
  · exact Cert.bounded n h
theorem ownerSecond :
    umean (split i).A (fun a => (fundsAt (split i) b j a)^2) ≤
      (preMass i b j)^2 * second (count i b j) := by
  rw [singleOwner i b j (fun r => r^2)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (bound _ (Cert.countBound i b j)) (sq_nonneg _))
  unfold law
  simp only [mul_pow,umean_mul_left,le_refl]
def firstOwner := preMass i b j * Cert.exactMean (count i b j)
def mixedOwner := ∑ k : Fin 512, if j=k then (preMass i b j)^2 * second (count i b j) else firstOwner i b j * firstOwner i b k
def bill := ∑ j, best (firstOwner i b j) (mixedOwner i b j)
def total (a : (split i).A) := obs i ((split i).unpack.symm (b,a))
theorem parts (a : (split i).A) : ∑ k, fundsAt (split i) b k a = total i b a := partition i _
theorem mixed :
    umean (split i).A (fun a => fundsAt (split i) b j a * total i b a) ≤ mixedOwner i b j := by
  simp_rw [←parts,mul_sum,umean_sum]
  apply sum_le_sum
  intro k _
  by_cases h : j=k
  · subst k
    rw [if_pos rfl]
    simpa only [pow_two] using ownerSecond i b j
  rw [if_neg h,firstOwner,firstOwner,←Cert.ownerFirst,←Cert.ownerFirst]
  exact (Terminal.joint i b j k h id id).le
theorem byOwner : umean (Hist i) (fun H => price (obs i H)) ≤ umean (split i).B (bill i) := by
  rw [←umean_equiv (split i).unpack.symm,umean_prod]
  apply umean_mono
  intro b
  exact byClass (total i b) (fundsAt (split i) b) (parts i b) (fun j a => groupNN _ _ _)
    (firstOwner i b) (mixedOwner i b) (fun j => (Cert.ownerFirst i b j).le) (mixed i b)
#print axioms byOwner
end
end Short2755.Primary.RootSize
