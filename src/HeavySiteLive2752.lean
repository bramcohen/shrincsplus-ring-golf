import HeavySitePass2752
import Uniform2752LargeSweepOrdinary

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Alias29.Digest (Ticket)

namespace LiveSite

theorem extent (p : Path) (u : ℕ) (owner : (p.site 0).val < u) (s : ℕ) :
    (p.site s).val < u*2^s := by
  have e := position p 0 s
  rw [zero_add] at e
  have le := Nat.mul_le_mul_right (2^s) owner
  change ((p.site 0).val+1)*2^s ≤ u*2^s at le
  rw [add_mul,one_mul] at le
  rw [e]
  exact lt_of_le_of_lt (Nat.mod_le _ _) (by have := small s (read p 0 s); omega)

theorem cutoff (p v : Path) (u : ℕ) (hp : (p.site 0).val < u)
    (hv : (v.site 0).val < u) (s : ℕ) (normal : normalTarget p s (v.site s).val) :
    1024 < u*2^s := by
  obtain ⟨a,h,⟨x,hx,eq⟩,date,_⟩ := normal
  have le := Nat.mul_le_mul_right (2^h) (extent p u hp a)
  change ((p.site a).val+1)*2^h ≤ (u*2^a)*2^h at le
  rw [add_mul,one_mul,mul_assoc u,← pow_add,date] at le
  by_contra bad
  have top : (p.site a).val*2^h+1024+x < 2049 := by omega
  rw [Nat.mod_eq_of_lt (v.site s).isLt,Nat.mod_eq_of_lt top] at eq
  have := extent v u hv s
  omega

variable {q : ℕ} (k : Fin 3) (a : Batch.Bucket q) (r : Ticket)

theorem visit (s : ℕ) (y : Site) (normal : normalTarget (Event.path k r) s y.val)
    (hit : Visited (Event.tapes k a) s y) : 1024 < Event.width k * 2^s := by
  obtain ⟨l,rfl⟩ := hit
  exact cutoff (Event.path k r) (Event.path k (a l)) _ (Event.owner k r).isLt
    (Event.owner k (a l)).isLt s normal

theorem other (p : Path) (t : ℕ) : (Cover.siteO p t).val = siteO p t := by
  unfold Cover.siteO Cover.otherPar Sibling step siteO
  cases p.dir t <;> simp <;> omega

theorem direct (t : ℕ) (hit : Visited (Event.tapes k a) t (Cover.siteD (Event.path k r) t)) :
    1024 < Event.width k * 2^t :=
  visit k a r t _ ⟨t,0,placed_D _ _,rfl,by decide⟩ hit

theorem outer (t : ℕ) (hit : Visited (Event.tapes k a) (t+1) (Cover.siteO (Event.path k r) t)) :
    1024 < Event.width k * 2^(t+1) := by
  refine visit k a r _ _ ⟨t,1,?_,rfl,by decide⟩ hit
  rw [other]
  exact placed_O _ _

end LiveSite
#print axioms LiveSite.extent
#print axioms LiveSite.cutoff
#print axioms LiveSite.visit
#print axioms LiveSite.other
#print axioms LiveSite.direct
#print axioms LiveSite.outer
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
