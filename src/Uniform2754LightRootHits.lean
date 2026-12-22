import Uniform2754LightRootSupport

/-! UNTESTED. Store four consecutive hit prices per group at stage
zero. Only the first two occupancy bases need to be copied. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired Reuse
noncomputable section
set_option maxHeartbeats 2400000

def rootMenu (p : Menu) (hits : ℕ → ℕ) : Menu :=
  fun g j => if j < 2 then p g j else hits (4*g+(j-4)/16)

def checkRootHits (p : Menu) (hits : ℕ → ℕ) : Bool :=
  (List.range 24).all fun n => hits n == p (n/4) (4+16*(n%4))

theorem ticketRoot_of_hits (u q : ℕ) (p base : Menu) (hits : ℕ → ℕ)
    (same : ∀ g < 6, ∀ j < 2, p g j = base g j)
    (ok : checkRootHits p hits = true) :
    ticketRoot u q p = ticketRoot u q (rootMenu base hits) := by
  apply ticketRoot_support
  · intro g hg j hj
    rw [rootMenu, if_pos hj]
    exact same g hg j hj
  · intro g hg d hd
    simp only [checkRootHits, List.all_eq_true, List.mem_range, beq_iff_eq] at ok
    have h := ok (4*g+d) (by omega)
    rw [show (4*g+d)/4=g by omega, show (4*g+d)%4=d by omega] at h
    rw [rootMenu, if_neg (by omega), show (4+16*d-4)/16=d by omega]
    exact h.symm

#print axioms ticketRoot_of_hits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
