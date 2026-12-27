import SignMenuRun2752
import SignPathSelectors

/-! Statement and proofs; built by the lead before landing.

Both half pointers of the menu entry, read through the half flags of the table, are menu pointers
of the opening: the pointer of side `i` is the half record `k` of the owner slice, with `k` below
25, and such a record is aligned, inside the 64 owner slices, and leaves room for 56 bytes below the
strict menu ceiling `0x100000`. -/
namespace Alias29.U2752.Signer.Scan.Stores.Menu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Cached (Args Valid)
set_option autoImplicit false
set_option maxRecDepth 8500

variable {s : MachineState} {g : Args} {i : Nat}

theorem ptr_half (v : Valid g) (hi : i < 2) :
    Cached.ptr g s i = MenuMiss.half g.owner.toNat i (s.getByte (g.table i)).toNat := by
  have := v.owner
  apply BitVec.eq_of_toNat_eq
  rw [Cached.ptr,v.half_nat hi,MenuMiss.half,MenuMiss.w,MenuMiss.menu,
    bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem ptr_inMenu (v : Valid g) (b : Bounds g s) (hi : i < 2) :
    PathWire.InMenu (Cached.ptr g s i) := by
  have cell := MenuMiss.half_cell v.owner hi (b.half_index i hi)
  rw [ptr_half v hi]
  obtain ⟨_, al, lo, hh, _⟩ := cell
  unfold MenuMiss.menu at lo hh
  unfold PathWire.InMenu
  omega

#print axioms ptr_half
#print axioms ptr_inMenu
end Alias29.U2752.Signer.Scan.Stores.Menu
