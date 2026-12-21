import Uniform2754ChainOrderedProofRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired

namespace Continuing
variable {s : ℕ}

def checkFrom {H : Type} (s : ℕ) (w : Path) (a : H → Path) (R : Ranks H)
    (b : PhysicalRanks.Column) (c : H → PhysicalRanks.Column) :=
  let y := completePath w b
  let v := fun j => completePath (a j) (c j)
  (∀ t, s ≤ t → t < 44 → Joined (paths v) (45-t) (t+1) (Sibling y t) ∨
      Paired.covered y v R t) ∧
    Guard (fun j => realize ((a j).site 44) (c j)) (realize (w.site 44) b)

def future {H : Type} [Fintype H] [DecidableEq H] (s : ℕ) (w : Path) (a : H → Path) (R : Ranks H) :=
  avg (fun c => avg (fun b => Masks.ind (checkFrom s w a R b c)))

variable {I J : Type} {P : I → Path} {Q : J → Path} {p : Fin 44} {t : ℕ}
theorem transfer (small : p.val < s) (c : I → PhysicalRanks.Column) (d : J → PhysicalRanks.Column)
    (ends : ∀ i, ∃ j, (P i).site 44 = (Q j).site 44 ∧ c i = d j)
    (hits : ∀ i t, p.val < t → t < 44 → inside (firstFrame k x p.val) (t-p.val) (nextSite (P i) t) →
      ∃ j, nextSite (P i) t = nextSite (Q j) t)
    (R : Paired.Ranks I) (S : Paired.Ranks J) (target : R.2=S.2)
    (rank : ∀ i t, p.val < t → t < 44 → nextSite (P i) t = Sibling (Event.path k x) t →
      ∃ j, nextSite (Q j) t = Sibling (Event.path k x) t ∧ stripDigits R.1 i t = stripDigits S.1 j t)
    (b : PhysicalRanks.Column) (h : checkFrom s (Event.path k x) P R b c) :
    checkFrom s (Event.path k x) Q S b d := by
  have sim := simOf c d ends hits
  refine ⟨?_,guardCopy ?_ h.2⟩
  · intro t ht u
    have a : p.val < t := by omega
    have lift (z : Joined (paths (fun i => completePath (P i) (c i))) (45-t) (t+1)
        (Sibling (completePath (Event.path k x) b) t)) :=
      sim.transfer (by omega : p.val < t+1) (by omega : 45-t+(t+1)=46)
        (show inside (firstFrame k x p.val) (t+1-(p.val+1)) (Sibling (completePath (Event.path k x) b) t) by
          rw [plays _ _ u,Nat.add_sub_add_right];exact inCone a) z
    rcases h.1 t ht u with q|q|⟨i,e,r⟩
    · exact Or.inl (lift q)
    · exact Or.inl (lift (visitedJoined _ _ _ _ q))
    change nextSite (completePath (P i) (c i)) t = Sibling (completePath (Event.path k x) b) t at e
    rw [sendTo _ _ u,plays _ _ u] at e
    obtain ⟨j,eq,rj⟩ := rank i t a u e
    refine Or.inr (Or.inr ⟨j,?_,?_⟩)
    · change nextSite (completePath (Q j) (d j)) t = Sibling (completePath (Event.path k x) b) t
      rw [sendTo _ _ u,plays _ _ u,eq]
    rw [← target,← rj]
    exact r
  intro i
  obtain ⟨j,r,q⟩ := ends i
  exact ⟨j,by rw [r,q]⟩

#print axioms transfer
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
