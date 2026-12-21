import Uniform2754OrderedExactHoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.WordPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ} (j : Fin 11) (Y : Fin n → Run)

def avoids (z : WordAt j) (D : Finset (Fin 4)) (r : Run) (x : WordAt j) :=
  ∀ d∈D,¬beats j z x r d

def oneWord (z : WordAt j) (D : Finset (Fin 4)) (r : Run) :=
  avg fun x => Contacts.Masks.ind (avoids j z D r x)

theorem noHit (z : WordAt j) (D : Finset (Fin 4)) (x : Fin n → WordAt j) :
    (∀ d∈D,¬hit j Y z x d) ↔ ∀ i,avoids j z D (Y i) (x i) := by
  constructor
  · exact fun h i d hd win => h d hd ⟨i,win⟩
  rintro h d hd ⟨i,win⟩
  exact h i d hd win

theorem independent (z : WordAt j) (D : Finset (Fin 4)) :
    avg (fun x => Contacts.Masks.ind (∀ d∈D,¬hit j Y z x d)) =
    ∏ i,oneWord j z D (Y i) := by
  simp_rw [noHit,Contacts.Masks.allProduct]
  unfold oneWord avg
  rw [prod_div_distrib,Fintype.prod_sum,Fintype.card_fun,prod_const,card_univ,Nat.cast_pow]

#print axioms independent
end Coins.Account.WordPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
