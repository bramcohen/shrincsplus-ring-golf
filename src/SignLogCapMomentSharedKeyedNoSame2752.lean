import SignLogCapMomentSharedInstalled2752
import SignLogCapMomentPaidBankInduction2752

/-! The installed stage clock cannot revisit unchanged Ready at the last level.
See docs/reduction/InstalledSharedNoSame2752.md. -/

namespace Alias29.U2752.LogCap.Price.FreshCut
open ShrincsGolf OracleComp RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (sub)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

/-- The first conjunct of the installed reached bounds for the actual keyed tree.
The conclusion also holds at stages that do not take a failure edge. -/
theorem installed_shared_keyed_no_same {D : Finset Query} (sk : SecretKey) (m : Message)
    (i : ℕ) (j : Level) (s : Fin 3) (r0 : (D → BitVec 256) → Prop)
    (n : ℕ) (g : D → BitVec 256)
    (live : liveAt sub sk (treeK sk) (markK sk) i (m,g) = some j)
    (shared : kindAt sub sk (treeK sk) (markK sk) i (m,g) = .shared)
    (last : j.val = 14) :
    let top := Top.root Top.scanFull sk
    let run := runC sk top m i r0
    let e0 := e0C sk top m i (treeF sk) (markF sk) s
    let Next := sharedNext sk m i (treeF sk) (markF sk) j s
    let stop := StopC sk m i (treeF sk) (markF sk) j Next
    let e := Chain.stageEnd run e0 stop
    ¬ readyOf sub sk (treeK sk) (markK sk) (m,g) (i+1) j.val (runState sub sk (m,g) (e (n+1) g)) := by
  intro top run e0 Next stop e
  let x : Sample D := (m,g)
  let c := cutTime sub sk (readyOf sub sk (treeK sk) (markK sk)) i x
  have atStart : c ≤ e0 g := by
    change c ≤ prefTime sk (treeK sk) (markK sk) s i x
    unfold prefTime
    rw [live]
    split
    next found => exact (Nat.find_spec found).1
    next => exact le_rfl
  have order : e0 g ≤ e (n+1) g := Chain.stageEnd_mono run e0 stop g (Nat.zero_le _)
  exact canonical_keyed_shared_last_no_ready sk x live last shared (e (n+1) g) (atStart.trans order)

#print axioms installed_shared_keyed_no_same

end
end Alias29.U2752.LogCap.Price.FreshCut
