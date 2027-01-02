import SignLogCapMomentSharedCyl2752
import SignLogCapMomentSharedSelectedWidth2752

/-! The reached shared stage context fixes its selected Owner width.
See docs/reduction/SharedReachedOwnerStage2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (sub)
open Uniform2752.Digest (Mark Place pick)
open Uniform2752.Loop (History)
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Digest (width)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem shared_width_pick_ctx {mk : Mark} {fs : History Place} {a : BitVec 256}
    {k : ℕ} {w : Width} (sh : Uniform2752.PhysSelect.kind mk fs a = .shared k w) :
    (pick mk a).map width = some w := by
  unfold Uniform2752.PhysSelect.kind at sh
  cases hp : pick mk a with
  | none => rw [hp] at sh; cases sh
  | some p =>
    rw [hp] at sh
    unfold Uniform2752.PhysSelect.kindOf at sh
    by_cases excluded : Uniform2752.PhysSelect.excluded fs p
    · rw [if_pos excluded] at sh
      cases sh
    · rw [if_neg excluded] at sh
      split at sh <;> cases sh <;> rfl

theorem shared_width_of_ctx {D : Finset Query} {α : Type}
    (sk : SecretKey) (top : OracleComp HashSpec α) (m : Message) (i : ℕ)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark) (r0 : (D → BitVec 256) → Prop)
    {g g' : D → BitVec 256} (ctx : ctxOf sk top m i r0 g = ctxOf sk top m i r0 g') :
    let tree := keyedView tree0 top
    let mark := keyedView mark0 top
    kindAt sub sk tree mark i (m, g) = .shared →
    kindAt sub sk tree mark i (m, g') = .shared →
    widthAt sub sk tree mark i (m, g) = widthAt sub sk tree mark i (m, g') := by
  intro tree mark shared shared'
  have hm : mark (m, g) = mark (m, g') := congrArg (fun c => mark0 m c.1) ctx
  have ha : scanReply sub sk i (m, g) = scanReply sub sk i (m, g') :=
    congrArg (fun c => c.2.2.1) ctx
  obtain ⟨w, hw⟩ := shared_kind_at sk tree mark sub shared
  obtain ⟨w', hw'⟩ := shared_kind_at sk tree mark sub shared'
  unfold widthAt
  rw [hw, hw']
  have p := shared_width_pick_ctx hw
  have p' := shared_width_pick_ctx hw'
  change (pick (mark (m, g)) (scanReply sub sk i (m, g))).map width = some w at p
  change (pick (mark (m, g')) (scanReply sub sk i (m, g'))).map width = some w' at p'
  rw [hm, ha] at p
  exact Option.some.inj (p.symm.trans p')

#print axioms shared_width_of_ctx
end Alias29.U2752.LogCap.Price
