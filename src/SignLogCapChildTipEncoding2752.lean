import SignLogCapChildEndpointHigh2752

/-! See docs/reduction/SignLogCapChildPhysicalTree2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (mkQuery query_word unpackWord)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
  (joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders (TreeModel RootModel lowBits lowBits_val wire wire_injective width oldWidth)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.Shortage (Ans)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable {h : Height} {g : Hash} {t : MachineState} {i j k : Nat}

open ShrincsGolfCandidate.S2795.Machine.Base (nat_lor_eq_add_of_shift)
open Signer.MenuChain (Triple)

def finalPacket (p o : Word) (x : Triple × Triple) : Query :=
  mkQuery 1 (by decide) (tipWords p o x.1 x.2)

def Bits (x : Triple × Triple) := x.1.hi.toNat < 2 ∧ x.2.hi.toNat < 2

theorem tagNat (p o : Word) {x : Triple × Triple} (b : Bits x) :
    (unpackWord (finalPacket p o x).2 0).toNat =
      1280 + x.1.hi.toNat * 2^40 + x.2.hi.toNat * 2^41 := by
  obtain ⟨l,r⟩ := b
  unfold finalPacket
  rw [query_word 1 (by decide) _ (by decide)]
  simp only [tipWords,BitVec.toNat_or,BitVec.toNat_shiftLeft]
  rw [Nat.mod_eq_of_lt (show x.1.hi.toNat <<< 40 < 2^64 by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (show x.2.hi.toNat <<< 41 < 2^64 by rw [Nat.shiftLeft_eq]; omega),
    show (1280 : Word).toNat = 1280 from rfl,Nat.or_comm _ 1280,← Nat.or_assoc,
    nat_lor_eq_add_of_shift (by decide : 1280 < 2^40),nat_lor_eq_add_of_shift (by omega)]

theorem tripleEq {x y : Triple} (lo : x.lo = y.lo) (mid : x.mid = y.mid)
    (high : x.hi.toNat = y.hi.toNat) : x = y := by
  have hi := BitVec.eq_of_toNat_eq high
  cases x
  cases y
  simp only [Triple.mk.injEq]
  exact ⟨lo,mid,hi⟩

theorem recoverPair {p o : Word} {x y : Triple × Triple} (a : Bits x) (b : Bits y)
    (e : finalPacket p o x = finalPacket p o y) : x = y := by
  have tag := tagNat p o a
  rw [e,tagNat p o b] at tag
  have read (i : Nat) (hi : i < 8) : tipWords p o x.1 x.2 i = tipWords p o y.1 y.2 i := by
    have same := congrArg (fun q : Query => unpackWord q.2 i) e
    unfold finalPacket at same
    simpa only [query_word 1 (by decide) _ (show i < 8*1 by omega)] using same
  unfold Bits at a b
  exact Prod.ext (tripleEq (x := x.1) (y := y.1) (read 2 (by decide)) (read 3 (by decide)) (by omega))
    (tripleEq (x := x.2) (y := y.2) (read 4 (by decide)) (read 5 (by decide)) (by omega))

end
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
