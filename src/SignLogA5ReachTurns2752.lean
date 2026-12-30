import SignLogA5ReachTip2752

/-! Close every physical owner turn at the actual installation. See A5Reach2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Signer.Scan
open SignerLog (sub)
open SignerLog.Scan.TargetStages.Retry.A5 (OfferAt)
open SignerLog.Scan.TargetStages.Retry.A5.Live.Physical (fromTip onSelected paidTips)
open SignerLog.CapIssue (SelectedCheck packetKey Statement)
open Alias29.U2752.Top (root scanFull)
open Signer.TopTokens (mark)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

theorem installedTurns : LocalTurns := by
  intro x d R a decode ring tab install init fr
  have pos : OfferAt x.p a := by
    constructor
    · rw [init.start.ready.fields 4328 (by decide) (by decide),
        ring.fields 4328 (by unfold Attached.Route.Fields; decide),ring.coords.first,
        BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := x.p.1.isLt; omega)]
    · rw [init.start.ready.fields 4320 (by decide) (by decide),RingRows.ringPosition ring]
  exact fromTip rfl (onSelected (x := x) decode ring init) (paidTips pos init.start)

theorem issueOfSelected {b : Keygen.Budget}
    (run : ∀ sk, Keygen.Local sub b KeygenTie.plan sk) (fits : b.bound < CYCLE_LIMIT)
    (accept : ∀ sk m h p, evalWithAnswerFn h (root scanFull sk) = some p →
      ∀ tree, AtReturn sk m h p tree →
        SelectedCheck (tailEntry sk m) tree h (mark p) m (packetKey h p)) : Statement :=
  installedTurns.issue run fits accept

#print axioms installedTurns
#print axioms issueOfSelected
end Alias29.U2752.LogCap
