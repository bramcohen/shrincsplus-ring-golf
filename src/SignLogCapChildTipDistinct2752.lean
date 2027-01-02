import SignLogCapChildRealPackets2752
import SignLogCapChildMark2752

namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

section
(joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.Shortage (Ans)
open scoped Classical
noncomputable section
variable {h : Height} {g : Hash} {t : MachineState} {i j k : Nat}

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (MarkBound replyMark chain)
open Signer.MenuChain (Triple walk unpack)

theorem replyHigh (a : Ans) : (unpack a).hi.toNat < 2 := by
  have bound := replyMark a
  unfold MarkBound at bound
  have lo := Nat.zero_le (unpack a).lo.toNat
  have mid := Nat.zero_le (unpack a).mid.toNat
  omega

theorem endpointHigh (g : Hash) (hdr : Word) (base d n : Nat) (x : Triple)
    (small : x.hi.toNat < 2) : (walk g hdr base d n x).1.hi.toNat < 2 := by
  induction n generalizing x with
  | zero => exact small
  | succ n ih =>
    rw [walk]
    exact ih _ (replyHigh _)

theorem chainHigh (g : Hash) (hdr : Word) (base d n : Nat) (x y : Triple) :
    (chain g hdr base d n x y).1.hi.toNat < 2 :=
  endpointHigh _ _ _ _ _ _ (replyHigh _)

theorem halfHigh (g : Hash) (t : MachineState) (o b k : Nat) :
    (halfValue g t o b k).1.hi.toNat < 2 :=
  chainHigh _ _ _ _ _ _ _

end
end

section
open ShrincsGolfCandidate.S2795.Wire (mkQuery query_word unpackWord)
(joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open scoped Classical
noncomputable section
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
end

section
(joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open scoped Classical
noncomputable section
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
end

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
