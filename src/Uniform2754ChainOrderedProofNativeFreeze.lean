import Uniform2754ChainOrderedProofNativeCaps
import Uniform2754ChainOrderedProofNativeClosePool
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census


open Reentry.Uniform2754.HighSource


open Reentry.Paired.Forest.Single.Prefix.Mixed.Ending (Below)


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (atTime)
theorem lowerMenu {k : Fin 3} {j s m M u : ℕ} {x : Offer} {t : Tick} (le : m≤M)
    (h : coveredBy u x (menuRate k j s M x) t) : coveredBy u x (menuRate k j s m x) t := by
  let r := atTime (j+1) x.1
  let P (d : ℕ) := ¬(r≠0 ∧ x.2=0) ∧ (x.2≠0 → cutoff s (s-(j+1)) r (x.2:ℤ) ≤ d)
  by_cases q : P m
  · have l : P M := ⟨q.1,fun hn => (q.2 hn).trans le⟩
    have e : menuRate k j s m x = menuRate k j s M x := by
      unfold P r at q l
      simp only [menuRate,form,if_pos q,if_pos l]
    exact e.symm ▸ h
  · unfold P r at q
    by_cases g : s=44
    · subst s
      simp only [coveredBy,menuRate,form,if_true,if_neg q] at h ⊢
      exact ⟨by simp,h.2⟩
    · simp only [coveredBy,menuRate,form,if_neg g,if_neg q] at h ⊢
      exact ⟨by simp,h.2⟩

theorem freeze {k : Fin 3} {j s M u : ℕ} {tag : Paired.Status → Group} {C : Group → Tick}
    (h : ∀ x∈menuAt j, coveredBy u x (menuRate k j s M x) (C (tag x.1)))
    {m : ℕ} (lo : m≤M) (r : Group) :
    Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Below (tick u (ceilingRates k j s m tag r)) (C r) :=
  certify _ _ _ _ _ _ _ (fun x hx => lowerMenu lo (h x hx)) r

#print axioms freeze
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
