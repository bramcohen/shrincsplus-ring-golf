import SignOwnerWinningFrame

/-! Read the winning pair, its query and its path from the memory
present before the second-pass scans. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open PathWire (owner ownerRow observed follow Linked)
open OwnerPath (top)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

variable {s t u d old : MachineState} {h : Tree} {q : Hash} {p : Place} {a : BitVec 256}
  {k : Fin 4} {r n : Nat}

/-- Read the scan-entry memory with the two root pointers that
the row and column scans supplied. No other registers are needed. -/
def withPair (s u : MachineState) :=
  (s.setReg .x17 (u.getReg .x17)).setReg .x18 (u.getReg .x18)

theorem Retains.withPair (s u : MachineState) : Retains s (Batch.withPair s u) :=
  fun _ _ => rfl

structure Reads (s u : MachineState) : Prop where
  kept : Untouched s u
  pair : Pair (regs s)
  left : u.getReg .x17 = s.getReg .x17
  right : u.getReg .x18 = s.getReg .x18

theorem Winner.reads (w : Winner h q s u t n) : Reads (withPair s u) u :=
  ⟨w.kept,w.site.pair,rfl,rfl⟩

theorem Untouched.high (keep : Untouched s u) (x : Word) (hi : 0x100070 ≤ x.toNat) :
    u.getMem x = s.getMem x :=
  keep x ⟨.inr hi,.inr (by omega),.inr (by omega),by rintro rfl; exact absurd hi (by decide)⟩
    (by rintro rfl; exact absurd hi (by decide))

private theorem Reads.entry {x : Word} (h : Reads s u) (hx : Entry x)
    (y : Word) (hi : y.toNat ≤ 16) : u.getMem (x+y) = s.getMem (x+y) := by
  apply h.kept.high
  obtain ⟨lo,lim,_⟩ := hx
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
  omega

private theorem Reads.label {x : Word} (h : Reads s u) (hx : Entry x) :
    PathWire.words u x = PathWire.words s x :=
  Prod.ext (h.kept.high _ (by have := hx.1; omega)) (h.entry hx 8 (by decide))

/-- Failed offers cannot change the eventual winner's query. -/
theorem Reads.query_eq (h : Reads s u) : query u = query s := by
  have l := h.label (x := s.getReg .x17) h.pair.1
  have r := h.label (x := s.getReg .x18) h.pair.2
  have eq : words u = words s := by
    funext i
    match i with
    | 0 => rw [words,words,h.kept.retains 4328 (by decide)]
    | 1 => rw [words,words,h.kept.retains 4320 (by decide)]
    | 2 => rw [words,words,h.left]; exact congrArg Prod.fst l
    | 3 => rw [words,words,h.left]; exact congrArg Prod.snd l
    | 4 => rw [words,words,h.right]; exact congrArg Prod.fst r
    | 5 => rw [words,words,h.right]; exact congrArg Prod.snd r
    | _+6 => rfl
  rw [query,query,eq]

/-- The pointer walk sees exactly the same children at every level. -/
theorem Reads.observed_eq (h : Reads s u) (links : Linked k r s) :
    observed k r u = observed k r s := by
  have walk (i : Nat) (hi : i ≤ top (owner k)) : follow k r u i = follow k r s i := by
    induction i with
    | zero => rw [follow,follow,h.left,h.right]
    | succ i ih =>
      have ok := (links.both h.pair (Nat.sub_le (top (owner k)) i)).1
      rw [OwnerPath.chosen,observed,show top (owner k) - (top (owner k) - i) = i by omega] at ok
      rw [follow,follow,ih (by omega)]
      unfold Lower.children
      rw [h.entry ok 16 (by decide)]
  exact funext fun j => walk _ (Nat.sub_le _ _)

theorem Reads.linked (h : Reads s u) (links : Linked k r s) : Linked k r u := by
  unfold Linked
  rw [h.observed_eq links]
  exact links

private theorem Reads.ownerNode (h : Reads s u) (links : Linked k r s) (j : Nat) :
    PathWire.ownerNode k r (observed k r s) u j =
      PathWire.ownerNode k r (observed k r s) s j :=
  h.label (links.both h.pair (Nat.sub_le _ _)).2

local notation "picked" => ownerRow a (PathWire.profile p)

/-- All 36 sibling values can be read before the failed offers.
Earlier strips retain their original input states. -/
theorem Reads.sibling_eq (h : Reads s u) (f : Attached.Route.Records p a old d s)
    (links : Linked (PathWire.profile p) picked s) :
    (h.kept.retains.records f).siblingValue = f.siblingValue := by
  funext i
  let ps := observed (PathWire.profile p) picked s
  let x := f.prior.earlier.siblingAt picked ps i
  have fromS := f.prior.earlier.source_at picked ps i
  have fromU : (h.kept.retains.records f).prior.earlier.Source picked ps i x := by
    rcases fromS with early|middle|⟨j,bound,slot,eq⟩
    · exact .inl early
    · exact .inr (.inl middle)
    exact .inr (.inr ⟨j,bound,slot,eq.trans (h.ownerNode links j).symm⟩)
  unfold Attached.Route.Records.siblingValue
  rw [h.observed_eq links,OwnerCodec.Earlier.source_eq fromU]

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
