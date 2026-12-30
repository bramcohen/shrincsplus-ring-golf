import SignLogCapPick2752

/-! See docs/reduction/SignLogCapPickBank2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (field draw other side Span loc)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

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

end Alias29.U2752.LogHeads.Bucket.Site
