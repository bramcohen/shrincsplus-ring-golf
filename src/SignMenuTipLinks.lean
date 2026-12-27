import OwnerMenu2752
import SignMenuOpeningLinks

/-! Statement and proofs; built by the lead before landing.

The menu links at the owner tip, from the result of the owner menu. The result holds the two
32-bit half link words of the destination, and the half record chosen by the selector holds the two
quarter pointers as preserved `Points`. Neither needs the fill and the return to end at the same
program counter: the half children read at the tip are the half pointers of the table, and the
quarter children of the selected half are the stored quarter records. The selected half and the
preservation of its links are explicit hypotheses. -/
namespace Alias29.U2752.Signer.Scan.Stores.Menu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Cached (Args Valid)
open Reveal.Opening (Row)
set_option autoImplicit false
set_option maxRecDepth 8500

variable {s t : MachineState} {g : Args}

private theorem zext_trunc' {x : Word} (h : x.toNat < 2^32) :
    (x.truncate 32).zeroExtend 64 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
  exact Nat.mod_eq_of_lt (by omega)

theorem half_child_links (v : Valid g) (bnd : Bounds g s)
    (hx : t.getReg .x17 = g.dest)
    (hl : t.getWord32 (g.link 0) = (Cached.ptr g s 0).truncate 32)
    (hr : t.getWord32 (g.link 1) = (Cached.ptr g s 1).truncate 32) (b : Bool) :
    Row.half.child t (t.getReg .x17) b = Cached.ptr g s (if b then 1 else 0) := by
  have ok : PathWire.InMenu (Cached.ptr g s (if b then 1 else 0)) :=
    ptr_inMenu v bnd (by cases b <;> decide)
  have small : (Cached.ptr g s (if b then 1 else 0)).toNat < 2^32 := by
    obtain ⟨_, hi, _⟩ := ok
    omega
  rw [Row.child, hx]
  cases b
  · have e : Row.half.addr g.dest false = g.link 0 := by
      rw [Row.addr, Args.link, show (atByte 0 <<< (2 : Nat)) = 0#64 from rfl, BitVec.add_zero]
      simp [Row.offset, signExtend12]
    rw [e, hl]
    exact zext_trunc' small
  · have e : Row.half.addr g.dest true = g.link 1 := by
      rw [Row.addr, Args.link]
      simp [Row.offset, signExtend12, atByte]
    rw [e, hr]
    exact zext_trunc' small

theorem half_inMenu_links (v : Valid g) (bnd : Bounds g s)
    (hx : t.getReg .x17 = g.dest)
    (hl : t.getWord32 (g.link 0) = (Cached.ptr g s 0).truncate 32)
    (hr : t.getWord32 (g.link 1) = (Cached.ptr g s 1).truncate 32) (b : Bool) :
    PathWire.InMenu (Row.half.child t (t.getReg .x17) b) := by
  rw [half_child_links v bnd hx hl hr b]
  exact ptr_inMenu v bnd (by cases b <;> decide)

#print axioms half_child_links
#print axioms half_inMenu_links
end Alias29.U2752.Signer.Scan.Stores.Menu

namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem
open Reveal.Opening (Row)
set_option autoImplicit false
set_option maxRecDepth 8500

open Signer.MenuMiss in
theorem quarter_child_points {o i k : Nat} {s' t : MachineState} (ho : o < 64) (hi : i < 2)
    (hk : k < 25) (hn : ∀ j < 2, nonce s' k j < 5)
    (l : Points o i k t (left s' o i k) (right s' o i k)) (b : Bool) :
    Row.quarter.child t (half o i k) b =
      quarter o i (if b then 1 else 0) (nonce s' k (if b then 1 else 0)) := by
  have c := half_cell ho hi hk
  rw [Row.child]
  change (t.getWord32 (half o i k + (if b then 4 else 0) + signExtend12 48)).zeroExtend 64 = _
  rw [quarter_word32 c t b]
  cases b
  · change (extractWord32 (t.getMem (links o i k)) 0).zeroExtend 64 = _
    rw [l.1]
    exact (quarter_cell ho hi (by decide) (hn 0 (by decide))).load32
  · change (extractWord32 (t.getMem (links o i k)) 1).zeroExtend 64 = _
    rw [l.2]
    exact (quarter_cell ho hi (by decide) (hn 1 (by decide))).load32

open Signer.MenuMiss in
theorem quarter_inMenu_points {o i k : Nat} {s' t : MachineState} (ho : o < 64) (hi : i < 2)
    (hk : k < 25) (hn : ∀ j < 2, nonce s' k j < 5)
    (l : Points o i k t (left s' o i k) (right s' o i k)) (b : Bool) :
    PathWire.InMenu (Row.quarter.child t (half o i k) b) := by
  rw [quarter_child_points ho hi hk hn l b]
  have hb : (if b then 1 else 0) < 2 := by cases b <;> decide
  obtain ⟨_, al, lo, hh, _⟩ := quarter_cell ho hi hb (hn _ hb)
  unfold menu at lo hh
  unfold PathWire.InMenu
  omega

open Stores.Cached (Args Valid) in
open Stores.Menu (Bounds) in
theorem PathWire.MenuLinks.of_links {g : Args} {s s' t : MachineState} {o i k : Nat}
    (v : Valid g) (bnd : Bounds g s) (hx : t.getReg .x17 = g.dest)
    (hl : t.getWord32 (g.link 0) = (Stores.Cached.ptr g s 0).truncate 32)
    (hr : t.getWord32 (g.link 1) = (Stores.Cached.ptr g s 1).truncate 32)
    (ho : o < 64) (hi : i < 2) (hk : k < 25) (hn : ∀ j < 2, Signer.MenuMiss.nonce s' k j < 5)
    (l : Signer.MenuMiss.Points o i k t (Signer.MenuMiss.left s' o i k)
      (Signer.MenuMiss.right s' o i k))
    (sel : Reveal.Opening.half t = Signer.MenuMiss.half o i k) :
    PathWire.MenuLinks t where
  halves b := Stores.Menu.half_inMenu_links v bnd hx hl hr b
  quarters b := by
    rw [sel]
    exact quarter_inMenu_points ho hi hk hn l b

#print axioms quarter_child_points
#print axioms quarter_inMenu_points
#print axioms PathWire.MenuLinks.of_links
end Alias29.U2752.Signer.Scan

namespace Alias29.U2752.Signer.OwnerMenu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Scan
set_option autoImplicit false

theorem Result.menuLinks {s u t : MachineState} {p : Word} {f a n : Nat} {q : Hash} {s' : MachineState}
    {o i k : Nat} (r : Result q s u t p f a n) (e : Entry s p f a n)
    (hx : t.getReg .x17 = (args s f a n).dest)
    (ho : o < 64) (hi : i < 2) (hk : k < 25) (hn : ∀ j < 2, MenuMiss.nonce s' k j < 5)
    (l : MenuMiss.Points o i k t (MenuMiss.left s' o i k) (MenuMiss.right s' o i k))
    (sel : Scan.Reveal.Opening.half t = MenuMiss.half o i k) :
    Scan.PathWire.MenuLinks t :=
  Scan.PathWire.MenuLinks.of_links e.valid (Scan.Stores.Menu.Table.bounds e.table e.valid e.degree)
    hx r.left r.right ho hi hk hn l sel

#print axioms Result.menuLinks
end Alias29.U2752.Signer.OwnerMenu
