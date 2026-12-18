import TrioLast
import TrioSplit
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest number trimmed)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
variable (i : Fin 31) (B : Fin (load i) → Path) (R : Matrix (load i)) (p q : Phys)

def single := trimmed i B R p * trimmed i B R q * kernel i B (dest i p) (dest i q) / (4*d .equal)
theorem splitTerm (h : LastPair i p q) :
    single i B R p q = feeProduct (joined i B R p) (number i B R p) (number i B R q) := by
  have e (t : Phys) : m i B (dest i t) = Cert.exactMean (number i B R t) :=
    congrArg Cert.exactMean (Rank.stable i B R (dest i t)).symm
  rw [single,kernel,if_neg h.distinct,e,e,feeProduct]
  have zero : Cert.exactMean 0 = 0 := by decide +kernel
  by_cases hp : number i B R p = 0
  · rw [hp,zero,zero_mul,mul_zero,mul_zero]
  by_cases hq : number i B R q = 0
  · simp only [hq,zero,mul_zero]
  obtain ⟨x,y⟩ := shared i B R p q h (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hq)
  unfold Trio.trimmed Trio.multiplier Trio.chosen
  rw [x,y]

theorem uniformSiblings (h : LastPair i p q) {n : ℕ} (hn : n ≤ 18) {z : ℚ} (hz : 0 ≤ z)
    (family : Finset (Fin n) → Fin (load i) → Path)
    (counts : ∀ E, number i (family E) R p = E.card ∧ number i (family E) R q = n-E.card)
    (fixed : ∀ E, joined i (family E) R p = z) :
    umean (Finset (Fin n)) (fun E => single i (family E) R p q) ≤ coin n (paired z) := by
  apply le_trans _ (groupedBound hz n hn)
  apply umean_mono
  intro E
  rw [splitTerm i _ R p q h,(counts E).1,(counts E).2,fixed]
#print axioms uniformSiblings
end
end Short2755.Primary.TrioCross
