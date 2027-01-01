import Uniform2752LargeFirstReadOrder

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (y : (z : Fin 11) → Naming q t c z)
    (fallback : Fin q) (v : Fin q → Donor.Tape45 (Event.width k))

variable (ok : p.Active k t r S c labels x y v)
include ok

local notation "name" => p.runLabel k t r S c labels x y fallback
local notation "visit" => p.runPoint k t r c x

theorem point_run_apart (z : Interval) (pt : z.finish = z.start)
    (a : Runs t c)
    (far : ¬ Rank.adjacent (Event.path k r) z.start ((paths45 k v (name a)).site z.start).val)
    (tie : z.start = (visit a).start → (visit a).continued = true) :
    preceding z (visit a) ∨ preceding (visit a) z := by
  rcases lt_trichotomy z.start (visit a).start with lt|eq|gt
  · exact Or.inl (Or.inl (pt.trans_lt lt))
  · exact Or.inl (Or.inr ⟨pt.trans eq,tie eq,(p.run_times k t r c x a).2.1⟩)
  exact Or.inr (Or.inl (p.run_gap k t r S c labels x y fallback v ok a _ gt far))

theorem point_extra_tie (i : Extras t c) (d : ℕ)
    (miss : ((paths45 k v (name (.inr (.inl i)))).site d).val ≠
      Rank.arrivalSite (Event.path k r) d) :
    d ≠ (visit (.inr (.inl i))).start := by
  intro eq
  subst d
  exact miss (p.run_witness k t r S c labels x y fallback v ok (.inr (.inl i))).1

#print axioms point_run_apart
#print axioms point_extra_tie
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
