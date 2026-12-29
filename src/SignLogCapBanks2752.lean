import SignLogCapReach2752
import SignLogCapFresh2752

/-! See docs/reduction/SignLogCapBanks2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (field draw other loc stateAddr)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

def floorAddr : Site → ℕ
  | .lower _ => 0xbfff8
  | .owner _ => 0x103ff8

def head (base : Word) (i : Fin 128) := base + (BitVec.ofNat 64 i.val <<< (2 : Nat))

structure Bank (z : Site) (s : MachineState) (base : Word) (tag : RowLabel → Fin 128)
    (ps : Fin 128 → List Word) (ends : Fin 128 → Word) (xs : List RowLabel) : Prop where
  dir : Directory s (head base) tag ps ends xs
  high : ∀ i, z.floorAddr + 8 ≤ (head base i).toNat
  room : ∀ i, ∀ q ∈ ps i, Room z.floorAddr q

variable {s t u : MachineState} {z : Site} {base : Word} {tag : RowLabel → Fin 128}
    {ps : Fin 128 → List Word} {ends : Fin 128 → Word} {xs : List RowLabel}
    {y : RowLabel} {b : Bool}

theorem Bank.move (a : Bank z s base tag ps ends xs) (mem : FixedFrom z.floorAddr s t) :
    Bank z t base tag ps ends xs :=
  ⟨⟨fun i => fixed_contents (a.dir.contents i) mem (a.high i) (a.room i),
    a.dir.apart⟩,a.high,a.room⟩

theorem Bank.raised (a : Bank z s base tag ps ends xs) :
    Bank z (Site.raised s) base tag ps ends xs :=
  a.move (fun _ _ => rfl)

theorem Bank.after (a : Bank z s base tag ps ends xs) (keep : Protected z s t)
    (root : s.getReg .x4 = z.rootAddr) (exit : Advanced z t u) :
    Bank z u base tag ps ends xs := by
  apply a.move
  intro q hq
  have safe : z.safe q := by
    cases z <;> simp only [floorAddr,Site.safe] at hq ⊢ <;> omega
  have ne : q ≠ z.rootAddr+24 := by
    intro eq
    rw [eq] at hq
    cases z <;> exact absurd hq (by decide)
  have addr : stateAddr t = z.rootAddr+24 := congrArg (· + 24) (keep.node.trans root)
  exact (exit.keep q (by rw [addr]; exact ne)).trans (keep.keep q safe ne)

theorem Bank.fresh (a : Bank z (raised s) base tag ps ends xs)
    (pc : s.pc = loc z.seek 18) (row : RootRow (raised s) b y) (zone : Zone z (raised s))
    (child : s.getReg .x4 = draw (raised s))
    (sibling : s.getReg .x4 ^^^ 64 = other (raised s)) (zero : Scan.saved (raised s) = 0)
    (array : Append.pointer (raised s) (other (raised s)+8) = base)
    (label : Append.pointer (raised s) (source (raised s)+24) = BitVec.ofNat 64 (tag y).val) :
    Fresh z s b y (ps (tag y)) (ends (tag y)) (group tag (tag y) xs) := by
  refine ⟨pc,row,zone,child,sibling,zero,?_,?_⟩
  · rw [firstHead,array,label]
    exact a.dir.contents (tag y)
  · intro q hq
    obtain ⟨lo,hi⟩ := a.room _ _ hq
    refine ⟨lt_of_lt_of_le ?_ lo,hi⟩
    unfold Scan.cur
    rw [zone.root]
    cases z <;> decide

end Alias29.U2752.LogHeads.Bucket.Site
