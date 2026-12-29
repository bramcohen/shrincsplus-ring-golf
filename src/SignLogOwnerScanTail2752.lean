import SignLogOwnerPairedScan2752

/-! A partner scan preserves the unvisited suffix and selects its head.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogHeads.Append (Chain pointer other_link)
open Alias29.U2752.LogHeads.Scan (selected cur saved scratch found)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Entry)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {s t u v : MachineState} {p q a : Word} {xs : List Word}

theorem record_link (e : Entry p) : 0x104000 ≤ (p+28).toNat ∧ (p+28).toNat < 2^32 := by
  obtain ⟨lo,hi,_⟩ := e
  have n : (28 : Word).toNat = 28 := rfl
  rw [BitVec.toNat_add_of_lt (by omega)]
  constructor <;> omega

theorem cursor_store (chain : Chain s a xs q) (high : 0x104000 ≤ a.toNat)
    (used : ∀ x ∈ xs, Entry x) (valid : accessValid (cur s) 4 = true)
    (low : (cur s).toNat < 0x104000) (w : BitVec 32) :
    Chain (s.setWord32 (cur s) w) a xs q := by
  have sep (x : Word) (hx : 0x104000 ≤ x.toNat) : cur s ≠ x := by
    intro eq
    rw [eq] at low
    omega
  induction chain with
  | nil head zero =>
    exact .nil head ((other_link valid head (sep _ high) w).trans zero)
  | @cons a x d ys head read node tail ih =>
    exact .cons head ((other_link valid head (sep _ high) w).trans read) node
      (ih (record_link (used x (by simp))).1 (fun y hy => used y (by simp [hy])))

theorem scan_suffix (ready : LogHeads.Scan.Ready s) (out : LogHeads.Scan.Result s u)
    (chain : Chain s (selected s) (p::xs) q) (used : ∀ x ∈ p::xs, Entry x)
    (low : (cur s).toNat < 0x104000) :
    selected u = p+28 ∧ Chain u (selected u) xs q := by
  obtain ⟨_,_,mem,tail⟩ := found chain out
  obtain ⟨high,fit⟩ := record_link (used p (by simp))
  have nz : p+28 ≠ 0 := by
    intro eq
    rw [eq] at high
    exact absurd high (by decide)
  have cursor : cur u = cur s := congrArg (· + 28) (out.regs .x4 (by unfold scratch; decide))
  have read : saved u = p+28 := by
    have same : u.getWord32 (cur s) =
        (s.setWord32 (cur s) ((p+28).truncate 32)).getWord32 (cur s) := by
      simp only [WordMem.getWord32_eq,MachineState.getMem,mem]
    rw [saved,cursor,pointer,same,WordMem.getWord32_setWord32_same]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,
      BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth,Nat.mod_eq_of_lt fit]
  have eq : selected u = p+28 := by rw [selected,read,if_neg nz]
  rw [eq]
  exact ⟨rfl,(cursor_store tail high (fun y hy => used y (by simp [hy]))
    ready.cursor low ((p+28).truncate 32)).keep mem⟩

#print axioms record_link
#print axioms cursor_store
#print axioms scan_suffix
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
