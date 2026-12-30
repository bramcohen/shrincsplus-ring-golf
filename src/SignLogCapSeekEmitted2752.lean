import SignLogCapSeekSuspend2752

/-! The list identities of the scan in docs/reduction/SignLogSeekInvariant2752.md,
section "Suspension on finite arrays":

    emitted(t,r+1) = emitted(t,r) ++ [orient(t,r)]   on equality
                   = emitted(t,r)                   on mismatch
    emitted(t,widthAt t) = emitted(t+1,0). -/
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree)
set_option autoImplicit false

variable {l : Tree} {s : M} {i t r : ℕ}

theorem batch_succ_hit (e : agrees l s i (orient t r) = true) :
    batch l s i t (r+1) = batch l s i t r ++ [orient t r] := by
  unfold batch
  rw [List.range_succ,List.map_append,List.filter_append]
  simp [e]

theorem batch_succ_miss (e : agrees l s i (orient t r) = false) :
    batch l s i t (r+1) = batch l s i t r := by
  unfold batch
  rw [List.range_succ,List.map_append,List.filter_append]
  simp [e]

theorem emitted_hit (e : agrees l s i (orient t r) = true) :
    emitted l s i t (r+1) = emitted l s i t r ++ [orient t r] := by
  unfold emitted
  rw [batch_succ_hit e,List.append_assoc]

theorem emitted_miss (e : agrees l s i (orient t r) = false) :
    emitted l s i t (r+1) = emitted l s i t r := by
  unfold emitted
  rw [batch_succ_miss e]

theorem emitted_width : emitted l s i t (widthAt t) = emitted l s i (t+1) 0 := by
  unfold emitted
  rw [List.range_succ,List.flatMap_append]
  simp [batch]

theorem emitted_zero_zero : emitted l s i 0 0 = [] := by
  simp [emitted,batch]

#print axioms emitted_hit
#print axioms emitted_miss
#print axioms emitted_width
end Alias29.U2752.LogHeads.Bucket.Site.S11
