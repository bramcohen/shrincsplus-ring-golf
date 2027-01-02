import SignLogCapMomentPaidBankInduction2752
import SignLogCapMomentSharedInstalled2752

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

/-- The concrete paid trace discharges the endpoint condition on
every reached stage at the final payment level. -/
theorem canonical_installed_shared_stages {D : Finset Query} (sk : SecretKey) (m : Message)
    (i : ℕ) (j : Level) (c : K D) (s : Fin 3)
    (prices : InstalledSharedFiberPrices sk m (treeF sk) (markF sk) i j c s) :
    InstalledSharedStages sk m (treeF sk) (markF sk) i j c s := by
  intro top tree mark trace strat r0 Next run e0 stop e pass fail reach
  refine ⟨?_,prices⟩
  intro n _ g reached _ last
  let x : Sample D := (m,g)
  have live : liveAt sub sk (treeK sk) (markK sk) i x = some j := reached.1.2.1
  have shared : kindAt sub sk (treeK sk) (markK sk) i x = .shared := reached.1.2.2.1
  have booked := le_e0C sk top m i (treeF sk) (markF sk) j s live
  have monotone : e0 g ≤ e (n+1) g :=
    Chain.stageEnd_mono run e0 stop g (Nat.zero_le _)
  exact canonical_keyed_shared_last_no_ready sk x live last shared _ (booked.trans monotone)

/-- Only the local conditional stage prices remain to instantiate the
canonical shared bound. -/
theorem canonical_shared_on_tables_of_fiber_prices {D : Finset Query} (sk : SecretKey) (m : Message)
    (i : ℕ) (hi : i < 2^25) (j : Level)
    (done : images2752.Termination)
    (cover : footprint (liftM (sub.run .sign (sk,m)) : OracleComp World _) ⊆ D)
    (prices : ∀ c (s : Fin 3), (∃ g,
      kap sk (Top.root Top.scanFull sk) m (treeF sk) (markF sk) i g = c ∧
      (onTables sk (treeF sk) (markF sk) m).live i g = some j) →
        InstalledSharedFiberPrices sk m (treeF sk) (markF sk) i j c s) :
    let t := onTables sk (treeF sk) (markF sk) m
    part sheet15Flow t i j .shared ≤ weight t i j * sheet15Flow.shared j :=
  canonical_shared_on_tables sk m i hi j done cover
    (reached_inputs_of_installed_stages sk m (treeF sk) (markF sk) i j
      (fun c s live => canonical_installed_shared_stages sk m i j c s (prices c s live)))

#print axioms canonical_live_cut_unread
#print axioms canonical_shared_on_tables
#print axioms canonical_shared_on_tables_of_fiber_prices
end
end Alias29.U2752.LogCap.Price.FreshCut
