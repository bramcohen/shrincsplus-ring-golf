import SignLogCapMomentSharedOpenEntry2752
import SignLogCapMomentOriginalFrozen2752

/-! Physical entry and liveness at every reached keyed shared stage.
See docs/reduction/SharedReachedPhysicalEntry2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (sub)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3800000

variable {D : Finset Query} (sk : SecretKey) (m : Message) (i : ℕ) (j : Level) (s : Fin 3)
    (r0 : (D → BitVec 256) → Prop) (g : D → BitVec 256)

/-- A reached stage starts at its physical HT request or Owner ring, below the fuel limit. -/
theorem canonical_shared_reached_entry (done : images2752.Termination) {n : ℕ} (hn : n ≤ s.val)
    (live : liveAt sub sk (treeK sk) (markK sk) i (m,g) = some j)
    (shared : kindAt sub sk (treeK sk) (markK sk) i (m,g) = .shared)
    (strat : stratAt sub sk (treeK sk) (markK sk) i (m,g) = s) :
    let top := Top.root Top.scanFull sk
    let run := runC sk top m i r0
    let e0 := e0C sk top m i (treeF sk) (markF sk) s
    let Next := sharedNext sk m i (treeF sk) (markF sk) j s
    let e := Chain.stageEnd run e0 (StopC sk m i (treeF sk) (markF sk) j Next)
    (∀ k, k < n → PassC sk m i (treeF sk) (markF sk) j Next k (e (k+1) g) (run g (e (k+1) g))) →
      openC (e n g) (run g (e n g)) ∧
      StageEnd (entryOf sub sk (m,g)) (treeK sk (m,g)) (hashOf ((m,g) : Sample D)) (markK sk (m,g))
        i j.val (layerOfNat (s.val-n)) (runState sub sk (m,g) (e n g)) ∧
      ¬ readyC sk m i (treeF sk) (markF sk) j (run g (e n g)).2 (run g (e n g)).1.state := by
  intro top run e0 Next e earlier
  cases n with
  | zero =>
    obtain ⟨fuel,opened,stage,quiet⟩ := canonical_shared_open_entry sk (m,g) live shared strat
      (FreshCut.closed_at_limit sk done m g)
    refine ⟨⟨fuel,opened⟩,?_,?_⟩
    · simpa only [Nat.sub_zero,layerOf] using stage
    · intro cut
      exact quiet ((readyC_iff sk top m i r0 (treeF sk) (markF sk) j g _).mp cut)
  | succ k =>
    have pass := earlier k (Nat.lt_succ_self _)
    have stage := (sharedNext_iff_stageEnd sk top m i r0 (treeF sk) (markF sk) j s
      (g := g) (n := k) (by omega) _).mp pass.2.1
    exact ⟨pass.1,by simpa only [Nat.sub_sub] using stage,pass.2.2⟩

/-- Reached stage liveness excludes the instantaneous failure alternative before pricing. -/
theorem canonical_shared_no_immediate_failure (done : images2752.Termination) {n : ℕ} (hn : n ≤ s.val)
    (live : liveAt sub sk (treeK sk) (markK sk) i (m,g) = some j)
    (shared : kindAt sub sk (treeK sk) (markK sk) i (m,g) = .shared)
    (strat : stratAt sub sk (treeK sk) (markK sk) i (m,g) = s) :
    let top := Top.root Top.scanFull sk
    let run := runC sk top m i r0
    let e0 := e0C sk top m i (treeF sk) (markF sk) s
    let Next := sharedNext sk m i (treeF sk) (markF sk) j s
    let e := Chain.stageEnd run e0 (StopC sk m i (treeF sk) (markF sk) j Next)
    (∀ k, k < n → PassC sk m i (treeF sk) (markF sk) j Next k (e (k+1) g) (run g (e (k+1) g))) →
      ¬ FailC sk m i (treeF sk) (markF sk) j n (e n g) (run g (e n g)) := by
  intro top run e0 Next e earlier
  obtain ⟨opened,_,quiet⟩ := canonical_shared_reached_entry sk m i j s r0 g done hn live shared strat earlier
  intro fail
  exact fail.elim (fun closed => closed opened) quiet

#print axioms canonical_shared_reached_entry
#print axioms canonical_shared_no_immediate_failure

end
end Alias29.U2752.LogCap.Price
