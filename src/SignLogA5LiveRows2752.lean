import SignLogA5FirstRow2752
import SignRouteMemory

/-! See SignLogA5LiveRows2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {h : Height} {s t u v : MachineState} {A c d : ℕ → ℕ} {j i k m n b e : ℕ}
  {L M : Finset (Slot h)} {x : Word}

structure Layout (h : Height) (A c : ℕ → ℕ) (s : MachineState) : Prop where
  inv : Inventory h s c
  start : ∀ j, 1 ≤ j → j < 2*h.count → beginAt s j = A j

def Target (A c : ℕ → ℕ) (L : Finset (Slot h)) (j e : ℕ) (x : Word) :=
  if j < h.count then ∃ i < c (2*j+e), x = w (A (2*j+e)+32*i)
  else ∃ y ∈ L, 20 ≤ y.2.val ∧ x = addrOf y

structure Cell (A c : ℕ → ℕ) (L : Finset (Slot h)) (s t : MachineState) (j b : ℕ) : Prop where
  low : t.getMem (w b) = s.getMem (w b)
  high : t.getMem (w (b+8)) = s.getMem (w (b+8))
  label : read t (b+24) = read s (b+24)
  flag : read t (b+28) = read s (b+28)
  links : ∀ e < 2, ∃ x, Target A c L j e x ∧
    s.getWord32 (w (b+4*e+16)) = x.truncate 32 ∧ t.getWord32 (w (b+4*e+16)) = x.truncate 32

def Rows (A c : ℕ → ℕ) (L : Finset (Slot h)) (s t : MachineState) :=
  ∀ j, 1 ≤ j → j < 2*h.count → ∀ i < c j, Cell A c L s t j (A j+32*i)

structure Book (A c : ℕ → ℕ) (L : Finset (Slot h)) (s t : MachineState) : Prop where
  left : Layout h A c s
  right : Layout h A c t
  cache : Paired L s t
  rows : Rows A c L s t

theorem empty (inv : PairedInventory h (fun _ => 0) s t) (cache : Paired (d := h) ∅ s t) :
    Book (beginAt s) (fun _ => 0) (∅ : Finset (Slot h)) s t :=
  ⟨⟨inv.left,fun _ _ _ => rfl⟩,⟨inv.right,fun j lo hi =>
    congrArg BitVec.toNat (inv.starts j lo hi)⟩,cache,fun _ _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩

theorem Layout.address (a : Layout h A c s) (lo : 1 ≤ j) (hi : j < 2*h.count) (le : i ≤ c j) :
    Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.record s j i = w (A j+32*i) := by
  have b := a.inv.cells j lo hi
  have size := b.size.trans b.high
  have := b.count
  apply BitVec.eq_of_toNat_eq
  rw [← a.start j lo hi,(b.records le_rfl).addr le,small (by omega)]
  rfl

theorem Layout.span (a : Layout h A c s) (lo : 1 ≤ j) (hi : j < 2*h.count) (lt : i < c j) :
    (A j+32*i)%8 = 0 ∧ 0x104000 ≤ A j+32*i ∧ A j+32*i+32 ≤ limitAt s j ∧
      A j+32*i+32 ≤ 0x800000 := by
  have b := a.inv.cells j lo hi
  have := b.low
  have := b.align
  have := b.count
  have := b.size
  have := b.high
  rw [← a.start j lo hi]
  omega

theorem Target.small (z : Target A c L j e x) (a : Layout h A c s)
    (lo : 1 ≤ j) (he : e < 2) : x.toNat < 2^32 := by
  unfold Target at z
  split at z
  next up =>
    obtain ⟨i,lt,rfl⟩ := z
    have := a.span (j := 2*j+e) (by omega) (by omega) lt
    rw [Signer.OwnerTip.small (by omega)]
    omega
  next =>
    obtain ⟨y,_,_,rfl⟩ := z
    have := Cache.span y
    omega

theorem Cell.child (row : Cell A c L s t j b) (a : Layout h A c s) (lo : 1 ≤ j)
    (he : e < 2) : ∃ x, Target A c L j e x ∧
      (s.getWord32 (w (b+4*e+16))).zeroExtend 64 = x ∧
      (t.getWord32 (w (b+4*e+16))).zeroExtend 64 = x := by
  obtain ⟨x,ok,l,r⟩ := row.links e he
  have round : (x.truncate 32).zeroExtend 64 = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
      BitVec.toNat_setWidth,Nat.mod_eq_of_lt (ok.small a lo he)]
  exact ⟨x,ok,by rw [l,round],by rw [r,round]⟩

theorem Cell.tip (row : Cell A c L s t j b) (leaf : h.count ≤ j) : Append.Row L s t b := by
  refine ⟨row.low,row.high,row.label,row.flag,?_⟩
  intro e he
  obtain ⟨x,ok,l,r⟩ := row.links e he
  rw [Target,if_neg (Nat.not_lt.mpr leaf)] at ok
  obtain ⟨y,live,half,rfl⟩ := ok
  exact ⟨y,live,half,l,r⟩

theorem Book.tip (a : Book A c L s t) (leaf : h.count ≤ j) (hi : j < 2*h.count) :
    Append.Rows L s t (A j) (c j) :=
  fun i lt => (a.rows j (by omega) hi i lt).tip leaf

#print axioms empty
#print axioms Layout.address
#print axioms Layout.span
#print axioms Target.small
#print axioms Cell.child
#print axioms Cell.tip
#print axioms Book.tip
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
