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
section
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
end

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

theorem traceFront (ys : List Bool) {t i : ℕ} {x : Site}
    (lo : 36≤t) (p : t ≤ i) (q : i < t+ys.length)
    (h : Geometry.reaches (w.site 36).val (t-36) x.val) :
    frontier w (i-36) (trace ys t x i) := by
  induction ys generalizing t x with
  | nil => simp at q;omega
  | cons b ys ih =>
    rw [List.length_cons] at q
    rw [trace]
    split
    · rename_i e
      subst i
      refine ⟨x,h,?_⟩
      cases b <;> simp [AliasSite,incoming,Geometry.same] <;> omega
    exact ih (by omega) (by omega) (by omega) (branchStep lo h)

theorem parentFront (w : Path) (e : Boundary) (lo : 36≤t) (hi : layer e < 45-t) :
    frontier w (t+1+layer e-36) (parentAt e (Sibling w t)) := by
  have z := tapeReach w.site w.dir w.follows 36 (t-36)
  rw [Nat.add_sub_of_le lo] at z
  have u : Geometry.reaches (w.site 36).val (t+1-36) (Sibling w t).val := branchStep lo z
  have f := traceFront (address e true) (t:=t+1) (i:=t+1+layer e) (by omega) (by omega)
    (by rw [addressLen];omega) u
  rw [(traceAddress e (address e true) _ _ (by omega)
    (by rw [addressLen];omega)).mpr ⟨true,[],by simp⟩] at f
  exact f
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
