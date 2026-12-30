import HeavyRates2752
import Uniform2754ChainLateProofGrid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {n j : ℕ} {k : Fin 3} {x : Ticket} {v : Population k n j x}

def youngSet (v : Population k n j x) := v.C ∪ window v (oldEnd j) (j+1)

theorem window_add (v : Population k n j x) {l m u : ℕ} (a : l ≤ m) (b : m ≤ u) :
    (window v l u).card = (window v l m).card + (window v m u).card := by
  have e : window v l u = window v l m ∪ window v m u := by
    ext i
    simp only [window,mem_union,mem_filter]
    by_cases r : i ∈ v.R <;> simp [r] <;> omega
  rw [e,card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro i h g
  exact (not_lt_of_ge (mem_filter.mp h).2.2) (mem_filter.mp g).2.1

theorem center_window (v : Population k n j x) (l u : ℕ) :
    (v.C ∪ window v l u).card = v.C.card + (window v l u).card := by
  apply card_union_of_disjoint
  exact v.separate.mono_right (fun _ h => mem_union_left _ (mem_filter.mp h).1)

theorem young_card (v : Population k n j x) :
    (youngSet v).card = (exactSnapshot v).profile.recent := by
  let z := j-j%4
  have hn : (youngSet v).card ≤ n := by simpa using card_le_univ (youngSet v)
  have e : (youngSet v).card =
      (v.C ∪ window v z (j+1)).card + (window v (z-4) z).card +
        (window v (z-8) (z-4)).card + (if j%4<2 then (window v (z-12) (z-8)).card else 0) := by
    rw [youngSet,center_window,center_window]
    have a := window_add v (l:=z-8) (m:=z-4) (u:=j+1) (by omega) (by unfold z; omega)
    have b := window_add v (l:=z-4) (m:=z) (u:=j+1) (by omega) (by unfold z; omega)
    have c := window_add v (l:=z-12) (m:=z-8) (u:=j+1) (by omega) (by unfold z; omega)
    change v.C.card + (window v (z - if j%4<2 then 12 else 8) (j+1)).card = _
    split_ifs <;> omega
  change _ = min n ((exactSnapshot v).w + (exactSnapshot v).X + (exactSnapshot v).Y +
    (if j%4 < 2 then (exactSnapshot v).Z else 0))
  exact (min_eq_right hn).symm.trans (congrArg (min n) e)

theorem young_iff (i : Fin n) (nc : i ∉ v.C) :
    i ∈ youngSet v ↔ oldEnd j < begins v i := by
  by_cases r : i ∈ v.R
  · simp [youngSet,window,nc,begins,r,(v.valid i r).2.1]
  · have u := (mem_union.mp ((mem_union.mp (v.all i)).resolve_right nc)).resolve_left r
    simp [youngSet,window,nc,begins,r,u]

#print axioms window_add
#print axioms center_window
#print axioms young_card
#print axioms young_iff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
