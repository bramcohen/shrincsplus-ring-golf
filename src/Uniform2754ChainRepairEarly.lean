import Uniform2754ChainRepairExposure
import Uniform2754ChainRepairOffset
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
variable {u t : ℕ}

theorem noPrior (h : lit (w.site s) s a u) (l : s+4≤36)
    (p : s≤t) (g : t<u) (r : u < s+4) : Reentry.event a w t=.silent := by
  by_contra m
  have d : ¬Models a w s .dark := by
    intro z
    have k := z.2 (t-s) (by omega)
    unfold slot at k
    rw [Nat.add_sub_of_le p] at k
    exact m k
  obtain ⟨v,f,_⟩ := directAt (a:=a) (w:=w) le_rfl l d (fun _ => rfl)
  have i : v≤t := le_of_not_gt fun y => m (f.2.2.2 _ p y)
  have zero (x : Site) (t : ℕ) : normal 0 s t x=x := by
    apply Fin.ext
    simp only [normal,siteAt,Fin.val_zero,Nat.cast_zero,mul_zero,sub_zero]
    omega
  have e := normalized (a':=a) (Timing.firstLit f l) le_rfl (by omega) (zero _ _).symm
  rw [zero] at e
  exact (ne_of_lt (i.trans_lt g)) (lit.unique e h)

#print axioms noPrior
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

