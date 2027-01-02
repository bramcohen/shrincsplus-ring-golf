import SignLogA5ChildPair2752

/-! See SignLogA5LinkCell2752.md. -/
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

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.LogRows (chain_end)
open Stores.Owner.Heap (headPtr)
open Alias29.U2752.LogHeads (cells cell)
open Alias29.U2752.LogHeads.Append (Chain)
variable {A c : ℕ → ℕ} {q : Word} {a : Fin 128} {xs : List Word} {b : ℕ}

def ClearOf (q : Word) (b : ℕ) := q.toNat < b ∨ b+28 ≤ q.toNat

structure Terminal (h : Height) (A c : ℕ → ℕ) (s : MachineState) (j : ℕ) (q : Word) : Prop where
  layout : Layout h A c s
  space : Spacing h s
  child : j = 2 ∨ j = 3
  room : endAt s j < limitAt s j
  range : InTable s j q
  whereAt : limitAt s j ≤ q.toNat ∧ q.toNat % 4 = 0 ∨
    ∃ i < c j, q.toNat = A j+32*i+28

theorem terminal (l : Layout h A c s) (space : Spacing h s) (child : j = 2 ∨ j = 3)
    (room : endAt s j < limitAt s j) (chain : Chain s (cells (headPtr s j) a) xs q)
    (used : ∀ x ∈ xs, ∃ i < c j, x = Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.record s j i) :
    Terminal h A c s j q := by
  have size : 3 < h.count := by cases h <;> decide
  have f := l.inv.cells j (by omega) (by omega)
  refine ⟨l,space,child,room,terminalRange f chain used,?_⟩
  rcases chain_end chain with rfl|⟨x,hx,rfl⟩
  · left
    obtain ⟨_,hi,al⟩ := f.head_range
    have pos : (headPtr s j).toNat = limitAt s j := rfl
    rw [cells,cell,BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · obtain ⟨i,lt,rfl⟩ := used x hx
    obtain ⟨_,_,_,max⟩ := l.span (j := j) (by omega) (by omega) lt
    refine .inr ⟨i,lt,?_⟩
    rw [l.address (by omega : 1 ≤ j) (by omega) lt.le]
    change (w (A j+32*i)+w 28).toNat = _
    unfold w
    rw [BitVec.ofNat_add]
    exact small (by omega)

theorem Terminal.align (d : Terminal h A c s j q) : q.toNat % 4 = 0 := by
  have := d.child
  have size : 3 < h.count := by cases h <;> decide
  rcases d.whereAt with hit|⟨i,lt,eq⟩
  · exact hit.2
  · have al := (d.layout.span (j := j) (by omega) (by omega) lt).1
    omega

theorem Terminal.clear (d : Terminal h A c s j q) (lo : 1 ≤ k) (hi : k < 2*h.count)
    (lt : i < bump c j 1 k) : ClearOf q (A k+32*i) := by
  have := d.child
  have size : 3 < h.count := by cases h <;> decide
  have lj : 1 ≤ j := by omega
  have hj : j < 2*h.count := by omega
  have index := d.space.indexed j d.child
  have range := d.range
  unfold InTable at range
  rw [d.layout.start j lj hj] at index range
  unfold ClearOf
  by_cases eq : k = j
  · subst k
    rw [bump,if_pos rfl] at lt
    have f := d.layout.inv.cells j lj hj
    have bound := f.room d.room
    have cnt := f.count
    rw [d.layout.start j lj hj] at cnt
    rcases d.whereAt with hit|⟨m,hm,pos⟩ <;> omega
  rw [bump,if_neg eq] at lt
  have bound := (d.layout.span lo hi lt).2.2.1
  rcases lt_or_gt_of_ne eq with left|right
  · have := d.layout.ordered d.space lo left hj
    omega
  · have sep := d.space.ordered j k lj right hi
    rw [d.layout.start j lj hj,d.layout.start k lo hi] at sep
    omega

#print axioms terminal
#print axioms Terminal.align
#print axioms Terminal.clear
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
