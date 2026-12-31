import SignLogA5Directory2752

/-! See SignLogA5Directory2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (JoinHeaders OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.LogRows (Buckets)
open Stores.Owner.Heap (headPtr)
open Alias29.U2752.LogHeads (cells cell)
open Alias29.U2752.LogHeads.Append (Chain pointer)
variable {A c e : ℕ → ℕ} {x y q : Word} {xs : List Word}
  {items : Fin 128 → List Word} {ends : Fin 128 → Word}

def UsedRegion (s : MachineState) (k : ℕ) (z : Word) :=
  (beginAt s k ≤ z.toNat ∧ z.toNat < endAt s k) ∨
  (limitAt s k ≤ z.toNat ∧ z.toNat < limitAt s k+512)

theorem Reads.region (layout : Layout h A c s) (child : k = 2 ∨ k = 3)
    (keep : ∀ z, UsedRegion s k z → u.getMem z = s.getMem z) :
    Reads A c k (headPtr s k) s u := by
  have size : 3 < h.count := by cases h <;> decide
  have f := layout.inv.cells k (by omega) (by omega)
  constructor
  · intro x hx
    obtain ⟨i,lt,rfl⟩ := hx.index layout child
    have addr := (f.records le_rfl).addr lt.le
    have := f.count
    apply keep
    left
    unfold beginAt at *
    omega
  · intro i
    obtain ⟨low,high,al⟩ := f.head_range
    have pos : (headPtr s k).toNat = limitAt s k := rfl
    rw [pointer,pointer,getWord32_eq,getWord32_eq,keep]
    right
    rw [alignToDword_toNat,cells,cell,BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · intro x hx
    obtain ⟨i,lt,rfl⟩ := hx.index layout child
    have addr := (f.records le_rfl).addr lt.le
    have := f.align
    have := f.size
    have := f.high
    have := f.count
    have off : (28 : Word).toNat = 28 := rfl
    rw [pointer,pointer,getWord32_eq,getWord32_eq,keep]
    left
    rw [alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)]
    omega

theorem UsedRegion.range {z : Word} (hz : UsedRegion s k z) (l : Layout h A c s)
    (child : k = 2 ∨ k = 3) :
    0x104000 ≤ z.toNat ∧ A k ≤ z.toNat ∧ z.toNat < limitAt s k+512 := by
  have size : 3 < h.count := by cases h <;> decide
  have f := l.inv.cells k (by omega) (by omega)
  have := f.count
  have := f.low
  have := f.size
  have := l.start k (by omega) (by omega)
  unfold UsedRegion at hz
  omega

theorem UsedRegion.below {z : Word} (hz : UsedRegion s k z) (l : Layout h A c s)
    (space : Spacing h s) (child : k = 2 ∨ k = 3) (lt : k < j) (hi : j < 2*h.count) :
    z.toNat < A j := by
  have sep := space.ordered k j (by omega) lt hi
  have := space.indexed k child
  have := l.start j (by omega) hi
  have := hz.range l child
  omega

theorem Pending.reads {a : BitVec 256} (d : Pending h A c j s u a)
    (space : Spacing h s) (child : k = 2 ∨ k = 3) : Reads A c k (headPtr s k) s u := by
  have size : 3 < h.count := by cases h <;> decide
  have := d.child
  have f := d.layout.inv.cells j (by omega) (by omega)
  have eq := f.count
  rw [d.layout.start j (by omega) (by omega)] at eq
  have := f.room d.room
  apply Reads.region d.layout child
  intro z hz
  have range := hz.range d.layout child
  apply d.keep _ (by omega)
  rcases lt_trichotomy k j with lt|same|gt
  · have := hz.below d.layout space child lt (by omega)
    omega
  · subst k
    unfold UsedRegion at hz
    omega
  · have := d.layout.ordered space (by omega) gt (by omega)
    omega

theorem WriteAt.reads {a : BitVec 256} {m : ℕ} {tw : Option ℕ}
    (d : WriteAt h A c j s u a m tw) (space : Spacing h s) (deep : 4 ≤ j)
    (child : k = 2 ∨ k = 3) : Reads A c k (headPtr s k) s u := by
  apply Reads.region d.layout child
  intro z hz
  have := d.hi
  have := hz.range d.layout child
  have := hz.below d.layout space child (j := j) (by omega) (by omega)
  exact d.keep _ (.inr (by omega)) (by omega) (by intros; omega)

theorem AtTip.reads {oracle : Hash} (atTip : AtTip h c s j) (layout : Layout h A c s)
    (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (out : Signer.OwnerMenu.Result oracle s t u h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j))
    (child : k = 2 ∨ k = 3) : Reads A c k (headPtr s k) s u := by
  have size : 3 < h.count := by cases h <;> decide
  have e := (atTip.entry layout leaf hi).1
  have frame : Stores.Owner.Heap.baseAt j < 0x103000 := by
    have := width h
    unfold Stores.Owner.Heap.baseAt
    omega
  apply Reads.region layout child
  intro z hz
  have := hz.range layout child
  have := hz.below layout atTip.space child (by omega) hi
  refine out.frame _ (e.outside _ (by omega)) (by omega) (.inl (by omega)) ?_
  intro x found
  have := Signer.OwnerTip.search_found found
  omega

#print axioms Reads.region
#print axioms UsedRegion.range
#print axioms UsedRegion.below
#print axioms Pending.reads
#print axioms WriteAt.reads
#print axioms AtTip.reads
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
