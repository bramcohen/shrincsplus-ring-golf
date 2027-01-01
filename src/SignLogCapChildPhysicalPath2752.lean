import SignLogCapChildRealPackets2752

/-! See docs/reduction/SignLogCapChildPhysicalTree2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (mkQuery query_word unpackWord)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
  (joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.Shortage (Ans)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable {h : Height} {g : Hash} {t : MachineState} {i j k : Nat}

inductive Below (i : Nat) : Nat → Prop
  | here : Below i i
  | step {k j : Nat} (prior : Below i k) (lo : 2*k ≤ j) (hi : j ≤ 2*k+1) : Below i j

theorem Below.bound (a : Below i j) : i ≤ j := by
  induction a with
  | here => exact le_rfl
  | step _ _ _ ih => omega

theorem Below.trans (a : Below i j) (b : Below j k) : Below i k := by
  induction b with
  | here => exact a
  | step _ lo hi ih => exact .step ih lo hi

theorem Below.parent (a : Below j k) (lo : 2*i ≤ j) (hi : j ≤ 2*i+1) : Below i k :=
  Below.trans (.step .here lo hi) a

theorem separate (pos : 1 ≤ i) (a : Below (2*i) j) (b : Below (2*i+1) j) : False := by
  induction a with
  | here => have := b.bound; omega
  | @step k j prior lo hi ih =>
    cases b with
    | here => have := prior.bound; omega
    | @step r _ other low high =>
      have eq : k = r := by omega
      exact ih (eq.symm ▸ other)

end
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
