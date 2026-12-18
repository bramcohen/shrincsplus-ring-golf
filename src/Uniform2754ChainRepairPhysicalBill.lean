import Uniform2754ChainRepairPhysicalPool
import Uniform2754ChainRepairPhysicalAlias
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


namespace Forest.Physical

def matrix (k : Fin 3) (n j : ℕ) (hi : j<44) (m : Fin 9) : ℚ :=
  if m=0 ∧ 1 < Return.floor k j then 0 else
  if m.val < 8 ∨ 35 ≤ j then
    Load.unitCap k * avg (fun y => ∑ g ∈ choices (span j) n m,roleQuote k y j n hi g)
  else
    Load.unitCap k * avg (fun y => ∑ g ∈ lastNames (span j) n,nameFee k n j hi y g)

theorem matrixLe {j : ℕ} (lo : 3≤n) (hi : j<44) (m : Fin 9) :
    piece k n j m ≤ matrix k n j hi m := by
  unfold matrix
  split
  next h => rw [h.1]; exact noTriple lo hi h.2
  split
  next h => exact roleCost hi m h
  next h =>
    have eq : m=8 := Fin.ext (by change m.val=8;omega)
    rw [eq]
    exact restCost hi

def tested (k : Fin 3) (n j : ℕ) (hi : j<44) (m : Fin 9) (q : ℚ) :=
  matrix k n j hi m ≤ q ∨ piece k n j m ≤ q

theorem tested.le {j : ℕ} {hi : j<44} {m : Fin 9} {q : ℚ}
    (t : tested k n j hi m q) (lo : 3≤n) : piece k n j m ≤ q :=
  t.elim ((matrixLe lo hi m).trans ·) id

theorem combined (G : Fin 3 → ℕ → ℕ) (p : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (last : Fin 3 → ℕ → ℕ → ℚ) (q : ℚ)
    (gap : ∀ k n,29 ≤ n → n ≤ 73 → Active k n → sharedInvoice k n (G k n))
    (start : ∀ k n,29 ≤ n → n ≤ 73 → Active k n →
      ∀ j,∀ _h : j<26, ∀ m,tested k n j (by omega) m (p k n j m))
    (late : ∀ k e,AtEndpoint k e →
      ∀ j,26≤j → ∀ hi : j<44,∀ m,tested k (e+1) j hi m (p k (e+1) j m))
    (short : ∀ k e,AtEndpoint k e →
      ∀ j,26≤j → j<34 → occurrenceCost (partialAt j 11) k (e+1) ≤ last k (e+1) j)
    (amount : program G p last ≤ q) :
    largeBill (during deepRate) ≤ q / 10^6 := by
  refine (pool G p last gap ?_ ?_ short).trans (div_le_div_of_nonneg_right amount (by positivity))
  · exact fun k n lo hi a j h m => (start k n lo hi a j h m).le (by omega)
  intro k e a j l h m
  have he := endpointRange a
  exact (late k e a j l h m).le (by omega)

#print axioms combined
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

