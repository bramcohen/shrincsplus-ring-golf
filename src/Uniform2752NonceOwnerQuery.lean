import R9aPaymentTraced2752

/-! See ReaderOwnerQuery2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap.OwnerPass (offerFrame)
open Stores.OwnerOffer (Tree Pair regs count query words Outside Snapshot)
open Stores.OwnerOffer.Callback (Done)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem query_after {s i : MachineState}
    (pair : Pair (regs s)) (snap : regs i = regs s)
    (fr : offerFrame s i) : query i = query s := by
  have left : i.getReg .x17 = s.getReg .x17 := congrArg Snapshot.left snap
  have right : i.getReg .x18 = s.getReg .x18 := congrArg Snapshot.right snap
  have high (p : Word) (lo : 0x104000 ≤ p.toNat) : i.getMem p = s.getMem p := by
    refine fr p ⟨by unfold Outside; omega,by omega,by omega,?_⟩ ?_ <;>
      rintro rfl <;> exact absurd lo (by decide)
  have next {p : Word} (ok : Stores.OwnerOffer.Entry p) :
      i.getMem (p+8) = s.getMem (p+8) := by
    obtain ⟨lo,hi,_⟩ := ok
    apply high
    rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
    omega
  have eq : words i = words s := by
    funext n
    match n with
    | 0 => rw [words,words,fr.region 4328 (.inl (by decide))]
    | 1 => rw [words,words,fr.region 4320 (.inl (by decide))]
    | 2 => rw [words,words,left]; exact high _ pair.1.1
    | 3 => rw [words,words,left]; exact next pair.1
    | 4 => rw [words,words,right]; exact high _ pair.2.1
    | 5 => rw [words,words,right]; exact next pair.2
    | _+6 => rfl
  rw [query,query,eq]

theorem Roots.queryEq {h : Stores.Owner.Height} {c : ℕ → ℕ}
    {s t i j : MachineState} {l : Tree} {a b : BitVec 256}
    (p : Roots h c s t) (left : Done l s i a) (right : Done l t j b)
    (eq : query s = query t) : query i = query j := by
  have ls : Pair (regs s) := ⟨p.first.entry p.inv.left,p.second.entry p.inv.left⟩
  have rs : Pair (regs t) := by
    change Stores.OwnerOffer.Entry (t.getReg .x17) ∧ Stores.OwnerOffer.Entry (t.getReg .x18)
    rw [p.left,p.right]
    exact ls
  exact (query_after ls left.snapshot left.frame).trans
    (eq.trans (query_after rs right.snapshot right.frame).symm)

theorem ReturnedOffer.queryEq {x : Paid} {s i : MachineState}
    (out : ReturnedOffer x s i) : query i = query s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,sel⟩ := out
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,p,_,chosen⟩ := sel
  exact query_after ⟨p.first.entry p.inv.left,p.second.entry p.inv.left⟩
    chosen.done.snapshot chosen.done.frame

#print axioms query_after
#print axioms Roots.queryEq
#print axioms ReturnedOffer.queryEq
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
