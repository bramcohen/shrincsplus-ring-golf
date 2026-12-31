import SignLogCapChildTipEncoding2752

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

open Signer.MenuChain (Triple)

def halves (h : Height) (g : Hash) (t : MachineState) (j k : Nat) : Triple × Triple :=
  ((halfValue g t (j-h.count) 0 (selectByte t k 0)).1,
   (halfValue g t (j-h.count) 1 (selectByte t k 1)).1)

theorem halfBits (h : Height) (g : Hash) (t : MachineState) (j k : Nat) :
    Bits (halves h g t j k) :=
  ⟨halfHigh _ _ _ _ _,halfHigh _ _ _ _ _⟩

theorem tip_eq_iff : tipQuery h g t j i = tipQuery h g t j k ↔
    halves h g t j i = halves h g t j k := by
  change finalPacket (t.getMem 4320) (BitVec.ofNat 64 (j-h.count)) (halves h g t j i) =
    finalPacket (t.getMem 4320) (BitVec.ofNat 64 (j-h.count)) (halves h g t j k) ↔ _
  exact ⟨recoverPair (halfBits _ _ _ _ _) (halfBits _ _ _ _ _),congrArg _⟩

def DistinctPairs (h : Height) (g : Hash) (t : MachineState) : Prop :=
  ∀ j, h.count ≤ j → j < 2*h.count →
    Function.Injective (fun k : Fin ((childLayout h).cap j) => halves h g t j k.val)

theorem tipUnique_iff : TipUnique h g t ↔ DistinctPairs h g t := by
  constructor
  · intro a j lo hi i k e
    exact a j lo hi (tip_eq_iff.mpr e)
  · intro a j lo hi i k e
    exact a j lo hi (tip_eq_iff.mp e)

end
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
