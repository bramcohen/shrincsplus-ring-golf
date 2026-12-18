import Uniform2754ChainRepairSixEnvelope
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

namespace Fees
structure Cap where
  width : ℕ → ℕ
  cost : ℕ → ℕ → ℚ
  weights : ℕ → Slice

def bulky (P : Cap) (s N a : ℕ) :=
  upperPrice s (P.width a) (N-a) (P.cost a) (P.weights a)

def capped (P : Cap) (s H : ℕ) (small : Supply) : Supply :=
  fun N k d => if k+d<H then small N k d else 6^d * bulky P s N (k+d)

theorem booked (j : Fin 11) (mid : j.val=7 ∨ j.val=8) (c H : ℕ) (ch : c≤H)
    (q z : ℕ) (E O : ℕ → ℕ → ℚ) (p : Rates) (P : Cap) (small : Supply)
    (positive : ∀ i l,0≤E i l)
    (rates : Valid n (4*j.val) q z p)
    (light : ∀ N≤n,∀ k d,k+d≤N → k+d<H →
       Visits.chart j c (price p (4*j.val) E) N k d ≤ small N k d)
    (heavy : ∀ a≤n,H≤a → Group (P.width a) (P.cost a) (P.weights a) E p a)
    (total : acceptTotals n (capped P (4*j.val) H small) O) :
    BlockBook q z n (4*j.val) E O (price p (4*j.val) E) (capped P (4*j.val) H small) := by
  refine Visits.closing j mid c _ _ _ _ _ _ positive (certified rates positive (by intros;exact le_rfl)) ?_ total
  intro N w k d t
  rw [capped]
  split
  · exact light N w k d t (by omega)
  exact rankBound j (heavy (k+d) (by omega) (by omega)) positive (by omega)
#print axioms booked
end Fees

end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

