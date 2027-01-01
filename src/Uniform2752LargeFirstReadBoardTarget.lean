import Uniform2752LargeFirstReadAccountRate
import Uniform2752LargeFirstReadBoardOrigin
import Uniform2752LargeFirstReadBoardJoint
import Uniform2752LargeFirstReadTagSum

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open UnionLaw Contacts.Sieve.Large
open Uniform2752InteriorBandTariff
namespace Board

variable {q h : ℕ} {P : Plan q} {p : Tariff} {k : Fin 3} {t : Timeline}
    {c : Change} {N : Type} {L : Finset (List Arc)} {d : ℕ}

theorem mark_target (w : Path) (j : ℕ) (en : ∀ xs ∈ L, Enumerated xs)
    (a : Markers (bundles P L d)) : Reads.target w (marked w j a) false := by
  obtain ⟨hl,hm⟩ := mem_sigma.mp a.choice.property
  obtain ⟨i,hi,eq,placed⟩ := marker_position w j a.choice.val
    (en _ (mem_filter.mp hl).1) hm a.slot
  exact ⟨j,i,placed,congrArg Interval.start eq.symm,hi⟩

theorem pool_target (w : Path) (j : ℕ) (U : Finset ℕ) (T : ℕ → Terms)
    (v : Keys (pool w U j T)) : Reads.target w (pointOf v) false := by
  obtain ⟨s,_,hs⟩ := mem_biUnion.mp v.property
  obtain ⟨m,hm,hv⟩ := mem_biUnion.mp hs
  obtain ⟨i,hi,eq,placed⟩ := (pick_rooted hm hv).1
  exact ⟨s.val,i,placed,eq,hi⟩

theorem board_target (r : Ticket) (x : p.History k t c) (j : ℕ) (U : Finset ℕ) (T : ℕ → Terms)
    (δ : Fin h → Shift) (date : N → ℕ) (en : ∀ xs ∈ L, Enumerated xs)
    (a : Board t c (Markers (bundles P L d)) (Keys (pool (Event.path k r) U j T)) N h) :
    let w := Event.path k r
    let loc := locations x (marked (D := bundles P L d) w j)
      (pointOf (B := pool w U j T)) (guardSource w δ) date r
    (loc a).continued = false → Reads.target w (loc a) (guarded a) := by
  intro w loc fresh
  rcases a with (m|v|g)|(i|e|f)|n
  · exact mark_target w j en m
  · exact pool_target w j U T v
  · exact guard_distant w (siteOf (δ g) + w.site 44) (δ g) (by simp)
  · exact (Bool.false_ne_true fresh.symm).elim
  · exact Reads.extra_frame (r := r) (x := x) e
  · exact (Bool.false_ne_true fresh.symm).elim
  exact (Bool.false_ne_true fresh.symm).elim

#print axioms board_target
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
