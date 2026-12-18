import Uniform2754OrdinaryHistoryProbeTreeReal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

def family (t : ℕ) (X : SetOfPaths) := X.image (Probe.later t)

theorem seamUse (tot : ∑ j,v j=1) (lo : 36≤t) (hi : t<44)
    {s : Leaves} (h : s ∈ all (45-t)) (e : Boundary)
    {u : ↥(entire w)} (time : 36+u.val.1.val=t+1+layer e)
    (site : u.val.2=parentAt e (Sibling w t))
    (keep : ∀ ys ∈ paths s,Probe.later t ys ∈ S) :
    Center.occupancy v S w ranks (family t (paths s)) u =
      if e ∈ banned s then 1 else 0 := by
  have test (a : Pattern u.val) (j : J) :
      (∀ q ∈ family t (paths s),q ∉ recorded w ranks S (some ⟨u,a⟩,j)) ↔
      e ∉ banned s := by
    simp only [family,forall_mem_image]
    simpa using (not_congr (touchedReport (ranks:=ranks) (j:=j) lo hi h e time site a keep))
  simp only [Center.occupancy,test]
  by_cases z : e ∈ banned s
  · simp only [z,not_true_eq_false,if_false,if_true,←sum_div,tot,sum_const,
      card_univ,nsmul_eq_mul,Pattern]
    rw [Fintype.card_prod,PhysicalRanks.cardColumn]
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_pow]
    rw [mul_comm (1020:ℚ),mul_one,div_self (by positivity)]
  simp [z]
#print axioms seamUse
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
