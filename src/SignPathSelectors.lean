import SignPathPointers
import SignOpening

/-! The selected half and quarter are read from byte four of the
first two metadata records. Those bytes were obtained by masking
a shifted ring index with one. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Reveal.Opening (Row Node half)
open Stores.OwnerOffer.Callback (Done)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {s t d old u : MachineState} {p : Place} {A : Word → Prop} {n b : Nat}

namespace PathWire

structure Header (s : MachineState) : Prop where
  table : PathData.Table s
  selector : ∀ a : Row, a.bit s

private theorem extract (old : Word) (x y bit : BitVec 8) :
    extractByte (replaceByte (replaceByte (replaceByte old 4 bit) 5 x)
      6 y) 4 = bit := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [extractByte_getLsbD]
  interval_cases i <;> simp [replaceByte]

private theorem mask (x : Word) :
    (x &&& 1).truncate 8 = 0 ∨ (x &&& 1).truncate 8 = 1 := by
  have small : (x &&& 1).toNat ≤ 1 := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  simp only [← BitVec.toNat_inj,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,
    show (0 : BitVec 8).toNat = 0 from rfl,show (1 : BitVec 8).toNat = 1 from rfl]
  omega

private theorem select {h : Stores.Owner.Height} (seek : Stores.Menu.AtSeek h s t)
    (i : Nat) (hi : i < 46) :
    extractByte (t.getMem (Stores.RingMeta.slot i)) 4 = 0 ∨
    extractByte (t.getMem (Stores.RingMeta.slot i)) 4 = 1 := by
  rw [seek.records i hi,Stores.RingMeta.item,Stores.RingMeta.packed,Stores.RingMeta.fields]
  rw [extract]
  exact mask _

theorem Header.of_seek {h : Stores.Owner.Height} (seek : Stores.Menu.AtSeek h s t)
    (table : PathData.Table t) : Header t := by
  refine ⟨table,?_⟩
  intro a
  cases a
  · exact select seek 0 (by decide)
  · exact select seek 1 (by decide)

theorem Header.move (data : Header s) (table : PathData.Table t)
    (kept : ∀ x : Word, x = 0x1440 ∨ x = 0x1448 → t.getMem x = s.getMem x) :
    Header t := by
  refine ⟨table,fun a => ?_⟩
  have same : t.getByte a.slot = s.getByte a.slot := by
    rw [MachineState.getByte,kept _ (by cases a <;> decide)]
    rfl
  rw [Row.bit,same]
  exact data.selector a

theorem Header.fixed (data : Header s) (kept : ∀ x : Word,
    x.toNat < 0x1928 ∨ (0x1980 ≤ x.toNat ∧ x.toNat < 0x2000) ∨
    (0x2060 ≤ x.toNat ∧ x.toNat < 0x80000) ∨ 0x800000 ≤ x.toNat →
    t.getMem x = s.getMem x) : Header t := by
  refine data.move (data.table.transfer (fun x lo _ => kept x (.inr (.inr (.inr (by omega)))))) ?_
  intro x hx
  apply kept
  rcases hx with rfl|rfl <;> decide

theorem Header.callback {a : BitVec 256} {h : Stores.OwnerOffer.Tree}
    (data : Header s) (done : Done h s t a) : Header t := by
  refine data.move (done.path_table data.table) ?_
  intro x hx
  rcases hx with rfl|rfl <;> apply done.frame <;>
    first | decide | unfold Stores.OwnerOffer.Callback.Away Stores.OwnerOffer.Outside; decide

/-- Each menu pointer addresses an aligned record in the 64 owner slices. -/
def InMenu (x : Word) :=
  0x80000 ≤ x.toNat ∧ x.toNat + 56 ≤ 0x100000 ∧ x.toNat % 8 = 0

theorem InMenu.ptr {i : Nat} (hi : i < 8192) : InMenu (Stores.Menu.ptr i) := by
  rw [InMenu,Stores.Menu.ptr,Stores.atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem InMenu.node {x : Word} (e : InMenu x) : Node x :=
  ⟨e.1,le_trans e.2.1 (by decide),e.2.2⟩

structure MenuLinks (s : MachineState) : Prop where
  halves : ∀ b, InMenu (Row.half.child s (s.getReg .x17) b)
  quarters : ∀ b, InMenu (Row.quarter.child s (half s) b)

end PathWire

theorem Attached.Route.Search.path_header
    (h : Attached.Route.Search A old d p n b u t) : PathWire.Header t :=
  PathWire.Header.of_seek h.seek h.table

end Alias29.U2752.Signer.Scan
