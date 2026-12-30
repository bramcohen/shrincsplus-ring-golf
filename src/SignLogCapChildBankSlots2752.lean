import SignLogCapChildAfter2752

/-! See docs/reduction/SignLogCapChildSuccessorBanks2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree Entry)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {s t u w entry : MachineState} {P Q : Word → Prop} {l : Tree} {p : Place}
  {c : Fin (newCT 0)} {b : Bool} {j i n H : Nat} {x d : Word} {y : RowLabel}
  {L : Layout H} {count depth modulus : Nat → Nat} {value : Nat → Nat → RowLabel}

variable {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}
    {xs ys : List RowLabel} {r m : Nat} {k : Fin 128}

def BankSlots (L : Layout H) (i n : Nat) (ps : Fin 128 → List Word) : Prop :=
  ∀ k, ∀ x ∈ ps k, ∃ j, j < n ∧ x.toNat = L.slot i j

theorem BankSlots.empty (L : Layout H) (i : Nat) : BankSlots L i 0 (fun _ => []) := by
  simp [BankSlots]

theorem BankSlots.add (a : BankSlots L i n ps) (pos : x.toNat = L.slot i n) (k : Fin 128) :
    BankSlots L i (n+1) (added ps k x) := by
  intro q z hz
  have old {r : Fin 128} (mem : z ∈ ps r) : ∃ j, j < n+1 ∧ z.toNat = L.slot i j := by
    obtain ⟨j,lt,eq⟩ := a r z mem
    exact ⟨j,by omega,eq⟩
  unfold added at hz
  split at hz
  · rcases List.mem_append.mp hz with prev|last
    · exact old prev
    · rw [List.mem_singleton.mp last]
      exact ⟨n,by omega,pos⟩
  · exact old hz

structure SlotBank (L : Layout H) (l : Tree) (p : Place) (s : MachineState) (b : Bool)
    (i n : Nat) (xs : List RowLabel) (ps : Fin 128 → List Word) (ends : Fin 128 → Word) : Prop where
  planted : Planted L.occupiedSpace l p s b xs (L.limit i) ps ends
  slots : BankSlots L i n ps

def SlotBanks (L : Layout H) (l : Tree) (p : Place) (s : MachineState) (b : Bool)
    (i r n m : Nat) (xs ys : List RowLabel) : Prop :=
  ∃ ps ends qs peer, SlotBank L l p s b i n xs ps ends ∧
    SlotBank L l p s (!b) r m ys qs peer ∧ ∀ k q, ends k ≠ peer q

theorem SlotBanks.swap (a : SlotBanks L l p s b i r n m xs ys) :
    SlotBanks L l p s (!b) r i m n ys xs := by
  obtain ⟨ps,ends,qs,peer,left,right,apart⟩ := a
  exact ⟨qs,peer,ps,ends,right,by simpa only [Bool.not_not] using left,
    fun q k => Ne.symm (apart k q)⟩

theorem SlotBanks.banks (a : SlotBanks L l p s b i r n m xs ys) :
    TwoBanks L.occupiedSpace l p s b xs ys := by
  obtain ⟨_,_,_,_,left,right,apart⟩ := a
  exact ⟨_,_,_,_,_,_,left.planted,right.planted,apart⟩

theorem SlotBanks.move (a : SlotBanks L l p s b i r n m xs ys)
    (out : Boundary (.owner l) s t) (fixed : Fixed s t) :
    SlotBanks L l p t b i r n m xs ys := by
  obtain ⟨ps,ends,qs,peer,left,right,apart⟩ := a
  exact ⟨ps,ends,qs,peer,⟨left.planted.move L.pool out fixed,left.slots⟩,
    ⟨right.planted.move L.pool out fixed,right.slots⟩,apart⟩

theorem SlotBanks.update
    (ours : Planted L.occupiedSpace l p s b xs (L.limit i) (added ps k x) (moved ends k x))
    (other : Planted L.occupiedSpace l p s (!b) ys (L.limit r) qs peer)
    (first : BankSlots L i n ps) (second : BankSlots L r m qs)
    (pos : x.toNat = L.slot i n)
    (apart : ∀ q z, ends q ≠ peer z) (free : ∀ q, peer q ≠ x+28) :
    SlotBanks L l p s b i r (n+1) m xs ys := by
  refine ⟨_,_,_,_,⟨ours,first.add pos k⟩,⟨other,second⟩,?_⟩
  intro q z
  unfold moved
  split
  · exact Ne.symm (free z)
  · exact apart q z

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
