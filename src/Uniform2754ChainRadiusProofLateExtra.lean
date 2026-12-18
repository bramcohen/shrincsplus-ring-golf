import Uniform2754ChainRadiusProofLateAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

def extraClear (q : ℕ) (i : Fin 4) (b : ℕ) :=
  empty (levelsAt 0) (rule q (4+i.val)) 521 510
    (Wide.demand q (Ordinary2754.cap q) 28 i 8 - q*(2^(i.val+1)-2)-b*2^(i.val+1)) 0

theorem allExtra : ([3,4,5,6,7,8,9,10].all fun q =>
    ([1,2,3].all fun i : Fin 4 => (List.range 5).all (extraClear q i))) = true := by
  decide +kernel

theorem extraHeights (i : Fin 4) :
    heights 8 (History2754.catalogue i 8) = levelsAt 0 := by
  fin_cases i <;> decide +kernel

theorem firstExtra (h : 3 ≤ n) (k : n ≤ 10) (hm : (mutedSet r).card ≤ 4)
    (i : Fin 4) (hi : 0 < i.val) :
    empty (heights 8 (History2754.catalogue i 8)) (rule n (4+i.val)) 521
      (Draws.ceiling 8 (History2754.catalogue i 8))
      (laterDue n (Ordinary2754.cap n) i r) 0 = true := by
  have a := List.all_eq_true.mp allExtra n (by simp;omega)
  have b := List.all_eq_true.mp a i (by fin_cases i <;> first | decide | simp at hi)
  have c := List.all_eq_true.mp b (mutedSet r).card (List.mem_range.mpr (by omega))
  unfold Draws.ceiling laterDue
  rw [extraHeights,Fintype.card_fin,show (levelsAt 0).sup id=510 by decide +kernel]
  exact c

def charges (r : Fin n → Choice) := fun i => laterDue n (Ordinary2754.cap n) i r
def requestsAt (m : Mask) (d : Fin 4) := earlySlots m d [0,1,2,3]

theorem firstExtraZero (h : 3 ≤ n) (k : n ≤ 10) (hm : (mutedSet r).card ≤ 4)
    (more : requestsAt m d ≠ []) (G : Cards → ℚ) (off : ∀ l : Cards, 0<l.length → G l=0) :
    stackList (fun _ => 8) (charges r) (program n d).early 521 (requestsAt m d) G = 0 := by
  cases e : requestsAt m d with
  | nil => contradiction
  | cons i ds =>
    have m0 : i ∈ requestsAt m d := by rw [e];simp
    have late : d.val < i.val := (mem_filter.mp (of_decide_eq_true (List.mem_filter.mp m0).2)).2
    rw [stackList]
    apply skip (firstExtra h k hm i (by omega))
    intro l hl
    have z : (fun a => G (l++a)) = fun _ => 0 := by
      funext a
      apply off
      simp;omega
    rw [z,Sparse.stackZero]

#print axioms firstExtraZero

theorem freeMask (h : 3 ≤ n) (k : n ≤ 10) (hm : (mutedSet r).card ≤ 4)
    (more : requestsAt m d ≠ []) (c : Context) (lim : ℕ) (v : Mask)
    (bound : c.common ≤ 2) (shift : Bool) (ns : List ℕ)
    (cost : 1 < ns.length + (if shift then 1 else 0)) :
    PackedRow.oneMask c n (Ordinary2754.cap n) lim (charges r) d m v (program n d) shift ns = 0 := by
  unfold PackedRow.oneMask
  apply firstExtraZero h k hm more
  intro a ha
  have big : c.common < (input d shift ns a).length := by
    cases shift <;> simp [input] at * <;> omega
  have z (l : Cards) : PackedRow.finalPrice c d shift ns a l = 0 := by
    unfold PackedRow.finalPrice listPrice
    dsimp only
    split
    · unfold ChainRim.evaluate
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => if_neg (fun e => Nat.not_le_of_lt big e.1)
    rfl
  simp only [z,Sparse.fineZero]

theorem freeRun (h : 3 ≤ n) (k : n ≤ 10) (hm : (mutedSet r).card ≤ 4)
    (more : requestsAt m d ≠ []) (c : Context) (lim : ℕ) (v : Mask)
    (bound : c.common ≤ 2) :
    PackedRow.run c n lim (∑ i,withheld d (r i)) (charges r) d m v (program n d) = 0 := by
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp (Sparse.smallPass h k r hm d)
  unfold PackedRow.run
  dsimp only
  rw [Sparse.skip a (fun ns hn => freeMask h k hm more c lim v bound false ns (by simpa using hn)),
      Sparse.skip b (fun ns hn => freeMask h k hm more c lim v bound true ns (by simp;omega)),add_zero]

#print axioms freeRun

theorem spareTotal (u : ℕ) (dom : Paired.History2754Arrival.domain 7 g)
    (h : 3 ≤ n) (k : n ≤ 10) (hm : (mutedSet r).card ≤ 4)
    (more : requestsAt m d ≠ [])
    (pair : stats d g r T (univ \ Cohorts.live T) .shared ≤ 2) :
    total8 T u (radiusPrice d m g r) = 0 := by
  have off (v : Mask) (j : ℕ) : menuPrice d m g r v 0 j = 0 := by
    let base := stats d g r T (univ \ Cohorts.live T)
    let c := adjust (radiusAt r) (dataCell d r base j)
    have eq : menuPrice d m g r v 0 j = max 0 (c.bill n d m v (program n d)) := by
      simp only [menuPrice,c,base,Prod.snd_zero,tsub_zero]
    rw [eq,Cell.bill]
    exact (congrArg (max (0:ℚ)) (freeRun h k hm more c.ctx c.limit v pair)).trans (max_self _)
  have one (v : Mask) : priceRow u d m g r v 0 * ((1:ℕ):ℚ) ≤ ((0:ℕ):ℚ) := by
    rw [reachedDot _ _ dom (Pilot.emptyReached _ _) (by exact Nat.zero_lt_succ 25)]
    simp [off]
  have bound := Sparse.totalPair (d:=d) (m:=m) u dom h k hm (scale:=1) (by decide) (fun _ => 0) pair one
  simp only [sum_const_zero,Nat.cast_zero,zero_div] at bound
  exact le_antisymm bound (total8Nonneg _ _)

#print axioms spareTotal

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
