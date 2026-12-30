import SignLogCapFixedContents2752
import SignLogCapDirectory2752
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

theorem Bank.fresh (a : Bank z (Site.raised s) base tag ps ends xs)
    (pc : s.pc = loc z.seek 18) (row : RootRow (Site.raised s) b y) (zone : Zone z (Site.raised s))
    (child : s.getReg .x4 = draw (Site.raised s))
    (sibling : s.getReg .x4 ^^^ 64 = other (Site.raised s)) (zero : Scan.saved (Site.raised s) = 0)
    (array : Append.pointer (Site.raised s) (other (Site.raised s)+8) = base)
    (label : Append.pointer (Site.raised s) (source (Site.raised s)+24) = BitVec.ofNat 64 (tag y).val) :
    Fresh z s b y (ps (tag y)) (ends (tag y)) (group tag (tag y) xs) := by
  refine ⟨pc,row,zone,child,sibling,zero,?_,?_⟩
  · rw [firstHead,array,label]
    exact a.dir.contents (tag y)
  · intro q hq
    obtain ⟨lo,hi⟩ := a.room _ _ hq
    refine ⟨lt_of_lt_of_le ?_ lo,hi⟩
    unfold Scan.cur
    rw [zone.root]
    cases z <;> simp only [floorAddr,rootAddr] <;> decide

end Alias29.U2752.LogHeads.Bucket.Site
