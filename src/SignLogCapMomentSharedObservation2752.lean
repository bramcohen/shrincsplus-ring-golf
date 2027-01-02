import SignLogCapMomentSharedCyl2752
import SignLogCapMomentCutQueries2752
import SignLogStartupRoot2752
import SignLogCapMomentWitness2752

/-! Scheduled observations bounded by native higher-row candidates.
See docs/reduction/SharedStageObservationFootprint2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open SignerLog (sub image)
open SignerLog.Scan.TargetStages (addr permitted SharedRowHistory row_not_in_shared_history root_calls_common)
open Alias29.U2752.MaskClasses (row2752)
open Uniform2752.Digest (Place)
open Uniform2752.Asked (calls)
open Uniform2752.GiveUp.Phys (selectPhys)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

def SharedObservedWindow {D : Finset Query} (sk : SecretKey) (i : ℕ) (j : Level)
    (x : Sample D) (p : Place) (r : Fin 3) (t : ℕ) : Prop :=
  runOpen sub sk x t ∧
    (StageEnd (entryOf sub sk x) (treeK sk x) (hashOf x) (markK sk x) i j.val
      (layerOf r) (runState sub sk x t) ∨
      LogCap.Cut (readyOf sub sk (treeK sk) (markK sk) x) (i+1) (j.val+1) (runState sub sk x t)) ∧
    SharedRowHistory (fsAt sub sk (treeK sk) (markK sk) i x) p r.val
      (calls (hashOf x) (execute image t (entryOf sub sk x)))

theorem shared_history_from_windows {D : Finset Query} (sk : SecretKey) (m : Message)
    (i : ℕ) (j : Level) (s : Fin 3) (r0 : (D → BitVec 256) → Prop) (g : D → BitVec 256)
    (p : Place) (live : liveAt sub sk (treeK sk) (markK sk) i (m,g) = some j)
    (b : Fin 3 → ℕ) (order : Antitone b)
    (above : ∀ r, cutTime sub sk (readyOf sub sk (treeK sk) (markK sk)) i (m,g) ≤ b r)
    (windows : ∀ r, SharedObservedWindow sk i j (m,g) p r (b r))
    (n : ℕ) (hn : n ≤ s.val) :
    let top := Top.root Top.scanFull sk
    let run := runC sk top m i r0
    let e0 := e0C sk top m i (treeF sk) (markF sk) s
    let Next := sharedNext sk m i (treeF sk) (markF sk) j s
    let stop := StopC sk m i (treeF sk) (markF sk) j Next
    let e := Chain.stageEnd run e0 stop
    SharedRowHistory (fsAt sub sk (treeK sk) (markK sk) i (m,g)) p (s.val-n) (readBefore sub sk m (e n g) g) := by
  intro top run e0 Next stop e
  let x : Sample D := (m,g)
  let rAt := fun k : ℕ => (⟨s.val-k,(Nat.sub_le _ _).trans_lt s.isLt⟩ : Fin 3)
  have first : e0 g ≤ b (rAt 0) := by
    have same : rAt 0 = s := Fin.ext (Nat.sub_zero _)
    rw [same]
    have window := windows s
    have hit : hitAt sk (treeK sk) (markK sk) s i j.val x (b s) := by
      refine .inl ⟨window.1,?_⟩
      exact window.2.1.elim Or.inl (fun cut => .inr (.inr cut))
    have exists_ : ∃ t, cutTime sub sk (readyOf sub sk (treeK sk) (markK sk)) i x ≤ t ∧
        hitAt sk (treeK sk) (markK sk) s i j.val x t := ⟨b s,above s,hit⟩
    change prefTime sk (treeK sk) (markK sk) s i x ≤ b s
    unfold prefTime
    rw [live,dif_pos exists_]
    exact Nat.find_min' exists_ ⟨above s,hit⟩
  have bound : ∀ k, k ≤ s.val → e k g ≤ b (rAt k) := by
    intro k
    induction k with
    | zero => intro _; exact first
    | succ k ih =>
      intro hk
      let r := rAt (k+1)
      have le : r ≤ rAt k := by change s.val-(k+1) ≤ s.val-k; omega
      have earlier : e k g ≤ b r := (ih (by omega)).trans (order le)
      have window := windows r
      have hit : stop k (b r) (run g (b r)) := by
        rcases window.2.1 with atRow | atCut
        · have row : r.val = s.val - k - 1 := by dsimp only [r,rAt]; omega
          have next := (sharedNext_iff_stageEnd sk top m i r0 (treeF sk) (markF sk) j s
            (g := g) (n := k) (by omega) _).mpr (by simpa only [layerOf,row] using atRow)
          exact .inr (.inl next)
        · exact .inr (.inr ((readyC_iff sk top m i r0 (treeF sk) (markF sk) j g _).mpr
            (.inr atCut)))
      by_contra no
      exact (Chain.firstAfter_min (run := run) (P := stop k) earlier (Nat.lt_of_not_ge no)) hit
  intro q hq
  exact (windows (rAt n)).2.2 q (readBefore_subset_of_le sub sk m (bound n hn) g q hq)

theorem shared_row_not_observed {D : Finset Query} (sk : SecretKey) (m : Message)
    (i t : ℕ) (g : D → BitVec 256) (p : Place) {s : Fin 3} {k : ℕ} (q : D)
    (selected : selectPhys (markK sk (m,g)) (fsAt sub sk (treeK sk) (markK sk) i (m,g))
      (scanReply sub sk i (m,g)) = some p)
    (stratum : Uniform2752.PhysSelect.stratum (fsAt sub sk (treeK sk) (markK sk) i (m,g)) p = some s.val)
    (below : k ≤ s.val)
    (history : SharedRowHistory (fsAt sub sk (treeK sk) (markK sk) i (m,g))
      p k (readBefore sub sk m t g))
    (allowed : permitted (addr k p) q.val) (row : row2752 q.val = some (addr k p)) :
    q ∉ sharedStageCoords sk (Top.root Top.scanFull sk) m i t g := by
  intro member
  rcases (Finset.mem_filter.mp member).2 with key | earlier | seed | index
  · have generic := (root_calls_common (hashOf (m,g)) sk q.val key).2
    rw [row] at generic
    cases generic
  · exact row_not_in_shared_history selected stratum below history allowed row earlier
  · have unlabelled := Uniform2752.GiveUp.LogRows.seed_row (zM sk m)
    rw [seed,unlabelled] at row
    cases row
  · obtain ⟨sa,eq⟩ := index_mem_message (entryOf sub sk (m,g)) (hashOf (m,g)) i
    have tag : unpackWord q.val.2 0 = 3 := by
      rw [index]
      unfold scanQuery
      rw [← eq]
      exact BitVec.eq_of_toNat_eq (Uniform2752.GiveUp.LogRows.message_tag _ _)
    exact allowed.1 tag

#print axioms shared_history_from_windows
#print axioms shared_row_not_observed

end
end Alias29.U2752.LogCap.Price
