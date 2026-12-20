import Uniform2754IncompletePrefixAutomatic
import Uniform2754IncompletePrefixRoll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem

theorem unusedMem (T : Finset (Fin q)) (ys : List (Fin q)) (a : Fin q) :
    a ∈ unused T ys ↔ a ∈ T ∧ a ∉ ys := by
  induction ys generalizing T with
  | nil => simp [unused]
  | cons i ys ih =>
    rw [unused,ih,mem_erase,List.mem_cons]
    tauto

namespace Source
variable (d : Source q)

def old := Uniform2754.HighSource.names d.marks

theorem unusedOld : unused univ d.old = univ \ Uniform2754.HighSource.owners d.marks := by
  ext i
  rw [unusedMem,mem_sdiff,old,nameMembership]

theorem freshSum (z : Spot) :
    ∑ i ∈ unused univ d.old, d.rate k j L i z = ((q-d.old.length : ℕ) : ℚ)/2048 := by
  have card : (unused univ d.old).card = q-d.old.length := by
    rw [unusedOld,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,nameLength]
    rfl
  have eq (i : Fin q) (hi : i ∈ unused univ d.old) : d.rate k j L i z = 1/2048 := by
    unfold old at hi
    rw [rate,if_neg ((unusedMem _ _ _).mp hi).2]
  rw [sum_congr rfl eq,sum_const,card,nsmul_eq_mul]
  ring

#print axioms freshSum
end Source
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
