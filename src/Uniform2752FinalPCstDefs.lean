import Uniform2752FinalPStatusMix
import Uniform2752FinalPProductStore
namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact
open scoped Classical BigOperators NNRat
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
def sparseSets {X K : Type} (p : X → Path) (key : X → K) (S : Finset X) (d : ℕ) :
    Finset (Finset X) :=
 @Finset.filter (Finset X)
   (fun T => ∀ x ∈ T, ∀ y ∈ T, key x = key y ∧
     ∀ i, d ≤ i → i < 44 → (p x).dir i = (p y).dir i)
   (Classical.decPred _) S.powerset
theorem mem_sparseSets {X K : Type} (p : X → Path) (key : X → K) (S : Finset X) (d : ℕ)
  (T : Finset X) :
  T ∈ sparseSets p key S d ↔ T ⊆ S ∧ ∀ x ∈ T, ∀ y ∈ T, key x = key y ∧
    ∀ i, d ≤ i → i < 44 → (p x).dir i = (p y).dir i := by
 unfold sparseSets
 rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_powerset]
def minSparseMass {X K : Type} (p : X → Path) (key : X → K) (S : Finset X) (d : ℕ) : ℚ≥0 :=
 (sparseSets p key S d).sup (fun T => (T.card : ℚ≥0) * (2 : ℚ≥0) ^ (44 - d))
theorem sparse_minSparseMass {X K : Type}
  (p : X → Path) (key : X → K) (S : Finset X) (d : ℕ) :
  Reentry.Sparse p key S d (minSparseMass p key S d : ℚ) := by
 intro T hT cond
 have hmem : T ∈ sparseSets p key S d := (mem_sparseSets p key S d T).mpr ⟨hT, cond⟩
 have h : (T.card : ℚ≥0) * (2 : ℚ≥0) ^ (44 - d) ≤ minSparseMass p key S d :=
  Finset.le_sup (f := fun T : Finset X => (T.card : ℚ≥0) * (2 : ℚ≥0) ^ (44 - d)) hmem
 exact_mod_cast h
def minHistoryMass (k : Fin 3) (j : ℕ) (S : Finset (Reentry.Core k)) (g : Paired.Status) : ℚ≥0 :=
 match g with
 | .centered => minSparseMass (Reentry.routeOf k) Reentry.blank S (4 * j)
 | .pending =>
     ((Event.width k - 1 : ℕ) : ℚ≥0) *
      minSparseMass (Reentry.routeOf k) Prod.fst S 0
 | .released a i rad mark =>
     (Paired.prepaid rad mark : ℚ≥0) *
      minSparseMass (Reentry.routeOf k) Reentry.blank S (4 * a + i + 1)
def suffixMass (k : Fin 3) {q : ℕ}
    (a : Fin q → Reentry.Core k) (v : Word44) (j : ℕ) (y : Reentry.Strip (Fin q)) : ℚ :=
 Lanes.mass (Reentry.future (Reentry.routeOf k ∘ a) v j y)
def laneTheta (q k_end r : ℕ) : ℚ :=
 if r = 0 ∨ k_end = 0 then 0
 else
  (Moment.width / Load.unitCap 0) * (16 : ℚ) * (2 : ℚ) ^ 44 *
   ((k_end : ℚ) / (q : ℚ)) * (2 : ℚ) ^ r / (2 : ℚ) ^ 16
#print axioms sparse_minSparseMass
end
end Uniform2754.ChainDetailed.Product
