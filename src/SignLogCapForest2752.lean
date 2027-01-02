import SignLogCapPick2752
import SignLogCapChildSteps2752
import SignLogCapTailWord2752

namespace Alias29.U2752.LogHeads.Bucket.Site
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (Span loc)
variable {z : Site} {s : MachineState} {b : Bool} {j : Nat} {y : RowLabel}

theorem Pick.scanRow (a : Pick z s b j) (limit : j < 12250)
    (high : z.floorAddr + 8 ≤ (z.itemPtr s b j).toNat)
    (span : Span (z.itemPtr s b j) 32) (data : Record s (z.itemPtr s b j) y) :
    RootRow s b y ∧ Zone z s := by
  rw [← a.current limit] at high span data
  have addr : alignToDword (Scan.cur s) = z.rootAddr+24 := by
    unfold Scan.cur
    rw [a.root]
    cases z <;> simp only [rootAddr] <;> decide
  have low : (z.rootAddr + 24).toNat < (source s).toNat := by
    refine lt_of_lt_of_le ?_ high
    cases z <;> rename_i layer <;> cases layer <;> decide
  have pos : (source s + 8).toNat = (source s).toNat + 8 := by
    have eight : (8 : Word).toNat = 8 := rfl
    have room := span.2
    unfold MEMORY_BYTES at room
    rw [BitVec.toNat_add_of_lt (by omega)]
    rfl
  constructor
  · refine ⟨a.ref,a.mode,?_,?_,?_,?_,span.load 24 (by decide) (by decide),?_,data⟩
    · rw [a.root]; cases z <;> simp only [Span,rootAddr] <;> decide
    · rw [a.frames.2]; exact child_span _ _
    · rw [a.frames.1]; exact child_span _ _
    · rw [a.bit]; cases b <;> decide
    · unfold Separate
      rw [addr]
      constructor <;> intro bad <;> have := congrArg BitVec.toNat bad <;> omega
  · refine ⟨a.root,?_,?_,?_,?_⟩
    · rw [a.frames.1]; cases z <;> cases b <;> simp only [Site.safe,childFrame,rootAddr] <;> decide
    · rw [a.frames.1,addr]; cases z <;> rename_i layer <;> cases layer <;> cases b <;> decide
    · cases z <;> simp only [floorAddr,Site.safe] at high ⊢ <;> omega
    · cases z <;> simp only [floorAddr,Site.safe] at high ⊢ <;> omega

theorem Pick.fromBank {base : Word} {tag : RowLabel → Fin 128} {ps : Fin 128 → List Word}
    {ends : Fin 128 → Word} {xs : List RowLabel}
    (a : Pick z (raised s) b j) (limit : j < 12250)
    (pc : s.pc = loc z.seek 18) (child : s.getReg .x4 = z.childFrame b)
    (high : z.floorAddr + 8 ≤ (z.itemPtr (raised s) b j).toNat)
    (span : Span (z.itemPtr (raised s) b j) 32)
    (data : Record (raised s) (z.itemPtr (raised s) b j) y)
    (bank : Bank z (raised s) base tag ps ends xs)
    (array : Append.pointer (raised s) (z.childFrame (!b)+8) = base)
    (label : Append.pointer (raised s) (z.itemPtr (raised s) b j + 24) =
      BitVec.ofNat 64 (tag y).val) :
    Fresh z s b y (ps (tag y)) (ends (tag y)) (group tag (tag y) xs) := by
  obtain ⟨row,zone⟩ := a.scanRow limit high span data
  refine bank.fresh pc row zone (child.trans a.frames.1.symm) ?_ a.empty ?_ ?_
  · rw [child,child_other,a.frames.2]
  · rw [a.frames.2]; exact array
  · rw [a.current limit]; exact label
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree)
open Signer.Scan.PathWire (owner profile)
open Signer.Scan.OwnerPath (top)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open TopSeek (loc Span)
def Resident (l : Tree) (p : Place) (s : MachineState) (b : Bool) (xs : List RowLabel) :=
  ∃ base ps ends, Append.pointer s ((Site.owner l).childFrame b + 8) = base ∧
    Bank (.owner l) s base (rowTag 0) ps ends xs ∧
    ∀ i, ∀ q ∈ ps i, EntryTree s (top (Signer.Scan.PathWire.owner (profile p))) q

variable {l : Tree} {p : Place} {s t : MachineState} {b : Bool} {j : Nat}
    {xs : List RowLabel} {y : RowLabel}

theorem Resident.move (a : Resident l p s b xs) (endAt : Boundary (.owner l) s t)
    (fixed : Fixed s t) : Resident l p t b xs := by
  obtain ⟨base,ps,ends,head,bank,trees⟩ := a
  refine ⟨base,ps,ends,?_,bank.move endAt.high,fun i q hq => fixed.tree (trees i q hq)⟩
  unfold Append.pointer at head ⊢
  rw [WordMem.getWord32_eq,endAt.keep _ (by unfold Site.safe; cases l <;> cases b <;> decide) (by cases l <;> cases b <;> decide)]
  rw [WordMem.getWord32_eq] at head
  exact head

theorem Resident.scan (a : Resident l p (raised s) (!b) xs)
    (pick : Pick (.owner l) (raised s) b j) (limit : j < 12250)
    (pc : s.pc = loc (Site.owner l).seek 18) (child : s.getReg .x4 = (Site.owner l).childFrame b)
    (current : EntryTree (raised s) (top (Signer.Scan.PathWire.owner (profile p)))
      ((Site.owner l).itemPtr (raised s) b j))
    (data : Record (raised s) ((Site.owner l).itemPtr (raised s) b j) y)
    (label : Append.pointer (raised s) ((Site.owner l).itemPtr (raised s) b j + 24) =
      BitVec.ofNat 64 (rowTag 0 y).val) :
    ∃ ps d, Fresh (.owner l) s b y ps d (group (rowTag 0) (rowTag 0 y) xs) ∧
      EntryTree (raised s) (top (Signer.Scan.PathWire.owner (profile p))) (source (raised s)) ∧
      ∀ q ∈ ps, EntryTree (raised s) (top (Signer.Scan.PathWire.owner (profile p))) q := by
  obtain ⟨base,ps,ends,head,bank,trees⟩ := a
  have valid := current.basic.1
  have span : Span ((Site.owner l).itemPtr (raised s) b j) 32 :=
    ⟨valid.2.2,valid.2.1.trans (by decide)⟩
  refine ⟨_,_,pick.fromBank limit pc child valid.1 span data bank head label,?_,trees _⟩
  rw [pick.current limit]
  exact current
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree Entry)
open Signer.Scan.PathWire (owner profile)
open Signer.Scan.OwnerPath (top)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
def Forest (P : Word → Prop) (s : MachineState) (j : Nat) (ps : Fin 128 → List Word) :=
  ∀ i, ∀ q ∈ ps i, EntryTree s j q ∧ Allocated P s j q

structure Planted (P : Word → Prop) (l : Tree) (p : Place) (s : MachineState) (b : Bool)
    (xs : List RowLabel) (base : Word) (ps : Fin 128 → List Word) (ends : Fin 128 → Word) : Prop where
  ptr : Append.pointer s ((Site.owner l).childFrame b + 8) = base
  bank : Bank (.owner l) s base (rowTag 0) ps ends xs
  trees : Forest P s (top (Signer.Scan.PathWire.owner (profile p))) ps
  cells : ∀ i, LinkCell P (ends i)

variable {P : Word → Prop} {s t : MachineState} {l : Tree} {p : Place}
    {b : Bool} {xs : List RowLabel} {base x : Word} {ps : Fin 128 → List Word}
    {ends : Fin 128 → Word} {j : Nat}

theorem Fixed.framePool (a : Fixed s t) (pool : Pool P) : TreeFrame P s t := by
  have keep (q : Word) (hq : P q) (i : Word) (hi : i.toNat ≤ 16) :
      t.getMem (q+i) = s.getMem (q+i) := by
    have e := pool.entry q hq
    unfold Entry at e
    apply a
    right; right; right
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  exact ⟨fun q range => a q (by unfold fixedAddr; omega),
    fun q hq => a q (.inr (.inr (.inr (pool.entry q hq).1))),
    fun q hq => keep q hq 8 (by decide),fun q hq => keep q hq 16 (by decide)⟩

theorem Forest.move (a : Forest P s j ps) (frame : TreeFrame P s t) : Forest P t j ps :=
  fun i q hq => frame.move (a i q hq).1 (a i q hq).2

theorem Forest.add (a : Forest P s j ps) (frame : TreeFrame P s t) (k : Fin 128)
    (tree : EntryTree s j x) (area : Allocated P s j x) : Forest P t j (added ps k x) := by
  intro i q hq
  unfold added at hq
  split at hq
  · rcases List.mem_append.mp hq with old|last
    · exact a.move frame k q old
    · rw [List.mem_singleton.mp last]
      exact frame.move tree area
  · exact a.move frame i q hq

theorem Planted.resident (a : Planted P l p s b xs base ps ends) : Resident l p s b xs :=
  ⟨base,ps,ends,a.ptr,a.bank,fun i q hq => (a.trees i q hq).1⟩

theorem Planted.move (a : Planted P l p s b xs base ps ends) (pool : Pool P)
    (out : Boundary (.owner l) s t) (fixed : Fixed s t) : Planted P l p t b xs base ps ends := by
  refine ⟨?_,a.bank.move out.high,a.trees.move (fixed.framePool pool),a.cells⟩
  have ptr := a.ptr
  unfold Append.pointer at ptr ⊢
  rw [WordMem.getWord32_eq,out.keep _ (by unfold Site.safe; cases l <;> cases b <;> decide) (by cases l <;> cases b <;> decide)]
  rw [WordMem.getWord32_eq] at ptr
  exact ptr
end

end Alias29.U2752.LogHeads.Bucket.Site
