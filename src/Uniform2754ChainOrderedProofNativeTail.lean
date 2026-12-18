import Uniform2754ChainOrderedProofLastFour
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d g : ℕ} {S : Finset Ticket}

def TailStable := ∀ (i : Fin n) (w : Ticket) (c : Col), v.H i w → v.H i (finishColumn k w c)
theorem markedClosedNative (gen : TailStable v) (e : realization k x j (span j) b xs)
    (i : Fin n) (bound : ∀ z ∈ xs,z.key=i → j+1+z.i ≤ d) :
    closedAt k d (batchOf (marked v xs i)) := by
  intro w hw c he
  rw [takeTicket] at hw ⊢
  refine ⟨gen i w c hw.1,?_⟩
  intro z mz eq
  have l : z.i < min 11 (45-j) := (Cover.Band.Trail.after _ e z mz).1.1
  unfold matchesAt
  rw [slotFinish w c (by omega) (fun q => he (q.trans_le (bound z mz eq)))]
  exact hw.2 z mz eq



namespace Close
theorem quietNative (gen : TailStable v) (i : Fin n) :
    closedAt k d (batchOf (v.H i)) := by
  intro w hw c _
  rw [takeTicket] at hw ⊢
  exact gen i _ _ hw


theorem currentNative (gen : TailStable v) (i : Fin n) (center : i ∈ v.C)
    (lo : 40 ≤ j) (hi : j<44) :
    One (closeTag k) (batchOf (v.H i)) ((Event.path k x).site 44)
      (batchOf (v.H i)).card (pointRate (j+1)) true := by
  refine ⟨le_rfl,by unfold pointRate;positivity,?_,fun w _ _ =>
    plainPrice (v.stay i center) hi (quietNative v gen _) _⟩
  rintro w hw ⟨c,hit⟩
  exact closeOnly (v.center i center _ ((takeTicket _ _).mp hw)) (by omega) hi (affectsTouch hit)


theorem freshLiveNative (gen : TailStable v) (i : Fin n) (hi : j<44) :
    One (closeTag k) (groupAt v i true) ((Event.path k x).site 44)
      ((batchOf (v.H i)).card*pointRate (begins v i)) 1 true := by
  have free := freeFresh v i
  have date := (beginsUpper v i).trans hi
  refine ⟨?_,by unfold pointRate;positivity,fun w h _ => (show (Event.path k w).site 44=(Event.path k x).site 44 from of_decide_eq_true (mem_filter.mp h).2),?_⟩
  · exact sparseCount (sparsePoint free date le_rfl _ _ (filter_subset _ _)
      (fun _ h => of_decide_eq_true (mem_filter.mp h).2))
  intro w _ _
  rw [mul_one]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (plainPrice free date (quietNative v gen _) (closeTag k w))
  exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩


theorem freshOffNative (gen : TailStable v) (i : Fin n) (hi : j<44) :
    One (closeTag k) (groupAt v i false) ((Event.path k x).site 44)
      (batchOf (v.H i)).card (guardUnits (begins v i)/2048) false := by
  have date := (beginsUpper v i).trans hi
  refine ⟨Nat.cast_le.mpr (card_filter_le ..),by unfold guardUnits;positivity,?_,?_⟩
  · rintro w hw ⟨c,hit⟩
    exact PhysicalRanks.loc (of_decide_eq_false (mem_filter.mp hw).2) (touchSupport (affectsTouch hit))
  rintro w hw ⟨c,hit⟩
  have age := actualAge v i (fun _ => w) ((takeTicket _ _).mp (mem_filter.mp hw).1)
    (by omega) (affectsTouch hit) (of_decide_eq_false (mem_filter.mp hw).2)
  have same : guardUnits (begins v i)/2048=pointRate (begins v i) := by
    unfold guardUnits pointRate
    rw [max_eq_right age,show (2048:ℚ)=2^11 by norm_num]
    field_simp
    rw [←pow_add,show 11-(44-begins v i)+min 11 (44-begins v i)=11 by omega]
  rw [same]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (plainPrice (freeFresh v i) date (quietNative v gen _) (closeTag k w))
  exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩

theorem perLabelNative {z : Cover.Mark (Fin n)} (v : Population k n p.val x)
    (e : realization k x p.val (span p.val) b xs) (lo : 40≤p.val)
    (stop : xs.getLast?=some z) (gen : TailStable v) (L : Finset (Fin n)) (i : Fin n) :
    One (forecast k x p z i) (partitioned v xs L i) ((Event.path k x).site 44)
      (mass v xs L i) (charge (p:=p) v xs z L i) (color v xs z L i) := by
  have mem := List.mem_of_getLast? stop
  by_cases own : i ∈ owners xs
  · simp only [forecast,partitioned,mass,charge,color,if_pos own]
    by_cases eq : i=z.key
    · subst i
      simp only [if_true,decide_true]
      have same (a : Cover.Mark (Fin n)) (ma : a ∈ xs) (same : a.key=z.key) : a=z :=
        (lastUnique e lo a ma _ same).trans (lastUnique e lo z mem _ rfl).symm
      have low : z.i < min 11 (45-p.val) := (Cover.Band.Trail.after _ e _ mem).1.1
      refine near (markedFree v e (by unfold span;omega) _ z.i
        (fun a ha eq => by rw [same _ ha eq])) ?_ lo (by omega)
      exact markedClosedNative v gen e _ (fun a ha eq => by rw [same _ ha eq])
    simp only [if_neg eq,decide_eq_false eq]
    exact unused _ _ (noReturnMarker v e lo stop i own eq)
  have ne : i ≠ z.key := fun q => own (q.symm ▸ owns mem)
  simp only [forecast,partitioned,mass,charge,color,if_neg own,if_neg ne]
  by_cases center : i ∈ v.C
  · simp only [if_pos center,mul_one]
    exact currentNative v gen i center lo p.isLt
  by_cases live : i ∈ L
  · simp only [if_neg center,if_pos live,decide_eq_true live]
    exact freshLiveNative v gen i p.isLt
  simp only [if_neg center,if_neg live,decide_eq_false live,mul_one]
  exact freshOffNative v gen i p.isLt

theorem reduceGuardNative {z : Cover.Mark (Fin n)} (v : Population k n p.val x)
    (e : realization k x p.val (span p.val) b xs) (lo : 40≤p.val)
    (stop : xs.getLast?=some z) (gen : TailStable v) :
    shortBatch (populationBatch v xs) k x ≤ closeInvoice (p:=p) v xs z := by
  let F := forecast k x p z
  let s := (Event.path k x).site 44
  let cost := fun a : Bucket n => PhysicalRanks.fraction s (fun i => F i (a i))
  refine le_trans (b:=∑ a ∈ Fintype.piFinset (populationBatch v xs),cost a) ?_ ?_
  · apply sum_le_sum
    intro a ha
    unfold shortGuard cost PhysicalRanks.fraction Masks.pass
    apply sum_le_sum
    intro c _
    apply mul_le_mul_of_nonneg_left _ (by unfold PhysicalRanks.uniform; positivity)
    exact indicMono fun hit => moved v e lo stop a ha c hit
  rw [limitSectors v p.isLt]
  exact sum_le_sum fun L _ => guardInvoice (combined (perLabelNative v e lo stop gen L))


theorem reducedNative (v : Population k n p.val x)
    (e : realization k x p.val (span p.val) b xs) (lo : 40≤p.val)
    (ne : xs ≠ []) (real : Reentry.Uniform2754.HighSource.history v.H b) (gen : TailStable v) :
    shortBatch (populationBatch v xs) k x / Fintype.card (Bucket n) ≤
      probability (Reentry.Uniform2754.HighSource.history v.H)*guardFee (p:=p) v xs := by
  have stop := List.getLast?_eq_some_getLast ne
  refine le_trans (div_le_div_of_nonneg_right (reduceGuardNative v e lo stop gen) (Nat.cast_nonneg _)) ?_
  rw [scaleIdentity,guardFee,stop]
  exact le_trans (mul_le_mul_of_nonneg_right (markedBound v (span_le _) (by unfold span;omega) real e)
    (scaledNN v _)) (le_of_eq (by ring))

#print axioms reducedNative
end Close
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
