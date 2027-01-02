import SignLogCapMomentPaidBankInduction2752
import SignLogCapMomentSharedConcrete2752

/-! Canonical unread conditioning for the shared prefix price.
See docs/reduction/CanonicalSharedPrefixUnread2752.md. -/

namespace Alias29.U2752.LogCap.Price.FreshCut
open ShrincsGolf OracleComp Alias29.Contest
open SignerLog (sub)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

theorem canonical_live_cut_unread {D : Finset Query} (sk : SecretKey) (m : Message)
    (i : ℕ) (j : Level) :
    LiveCutUnread (D := D) sk m (treeF sk) (markF sk) i j := by
  intro g live
  let x : Sample D := (m,g)
  let ready := readyOf sub sk (treeK sk) (markK sk)
  have status := Cuts.segment_status (L := CYCLE_LIMIT) ready (runOpen sub sk) (runState sub sk) x i j live
  obtain ⟨n,found,_,_⟩ := Cuts.status_some status
  have same :
      cutT sk (Top.root Top.scanFull sk) m (treeF sk) (markF sk) i g = cutTime sub sk ready i x := by
    change Cuts.timeL (ready x) (runOpen sub sk x) (runState sub sk x) CYCLE_LIMIT i =
      Cuts.time (ready x) (runOpen sub sk x) (runState sub sk x) CYCLE_LIMIT i
    unfold Cuts.timeL Cuts.time
    rw [found] <;> rfl
  change scanQuery sub sk i x ∉ callsG sk m g
    (cutT sk (Top.root Top.scanFull sk) m (treeF sk) (markF sk) i g)
  rw [same]
  exact canonical_hunread sk x live

/-- The shared prefix and tail price applies to the canonical tables,
with unreadness supplied by the concrete live signing trace. -/
theorem canonical_shared_on_tables {D : Finset Query} (sk : SecretKey) (m : Message)
    (i : ℕ) (hi : i < 2^25) (j : Level)
    (done : images2752.Termination)
    (cover : footprint (liftM (sub.run .sign (sk,m)) : OracleComp World _) ⊆ D)
    (estimates : ReachedInputs sk m (treeF sk) (markF sk) i j) :
    let t := onTables sk (treeF sk) (markF sk) m
    part sheet15Flow t i j .shared ≤ weight t i j * sheet15Flow.shared j :=
  shared_on_tables_of_unread sk m (treeF sk) (markF sk) i hi j done cover
    (canonical_live_cut_unread sk m i j)
    (shared_of_reached sk m (treeF sk) (markF sk) i j estimates)

#print axioms canonical_live_cut_unread
#print axioms canonical_shared_on_tables
end
end Alias29.U2752.LogCap.Price.FreshCut
