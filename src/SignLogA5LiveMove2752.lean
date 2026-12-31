import SignLogA5LiveReads2752

/-! See SignLogA5LiveRows2752.md. -/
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

variable {h : Height} {s t u v : MachineState} {A c d : ℕ → ℕ} {j i k m n b e : ℕ}
  {L M : Finset (Slot h)} {x : Word}

def Keeps (s t : MachineState) (b : ℕ) :=
  ∀ i < 4, t.getMem (w (b+8*i)) = s.getMem (w (b+8*i))

theorem Keeps.read32 (keep : Keeps s t b) (al : b%8 = 0) (hi : b+32 ≤ 0x800000)
    (i : ℕ) (le : b ≤ i) (lt : i < b+32) : t.getWord32 (w i) = s.getWord32 (w i) := by
  let k := (i-b)/8
  have eq : alignToDword (w i) = w (b+8*k) := by
    apply BitVec.eq_of_toNat_eq
    unfold k
    rw [alignToDword_toNat,small (by omega),small (by omega)]
    omega
  rw [getWord32_eq,getWord32_eq,eq,keep k (by unfold k; omega)]

theorem Target.move (z : Target A c L j e x) (more : ∀ i, c i ≤ d i) (sub : L ⊆ M) :
    Target A d M j e x := by
  unfold Target at z ⊢
  split
  next yes =>
    rw [if_pos yes] at z
    obtain ⟨i,hi,rfl⟩ := z
    exact ⟨i,lt_of_lt_of_le hi (more _),rfl⟩
  next no =>
    rw [if_neg no] at z
    obtain ⟨y,mem,half,rfl⟩ := z
    exact ⟨y,sub mem,half,rfl⟩

theorem Cell.move (row : Cell A c L s t j b) (al : b%8 = 0) (hi : b+32 ≤ 0x800000)
    (more : ∀ i, c i ≤ d i) (sub : L ⊆ M) (l : Keeps s u b) (r : Keeps t v b) :
    Cell A d M u v j b := by
  have x := l.read32 al hi
  have y := r.read32 al hi
  refine ⟨(r 0 (by decide)).trans (row.low.trans (l 0 (by decide)).symm),
    (r 1 (by decide)).trans (row.high.trans (l 1 (by decide)).symm),?_,?_,?_⟩
  · unfold read
    rw [y (b+24) (by omega) (by omega),x (b+24) (by omega) (by omega)]
    exact row.label
  · unfold read
    rw [y (b+28) (by omega) (by omega),x (b+28) (by omega) (by omega)]
    exact row.flag
  · intro e he
    obtain ⟨z,target,one,two⟩ := row.links e he
    exact ⟨z,target.move more sub,(x _ (by omega) (by omega)).trans one,
      (y _ (by omega) (by omega)).trans two⟩

def Apart (A c : ℕ → ℕ) (h : Height) (s t : MachineState) (j : ℕ) :=
  ∀ k, 1 ≤ k → k < 2*h.count → k ≠ j → ∀ i < c k, Keeps s t (A k+32*i)

theorem Layout.grow (a : Layout h A c s) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (room : endAt s j < limitAt s j) (up : Update s u j 1) : Layout h A (bump c j 1) u :=
  ⟨a.inv.append up lo hi room,fun m l r =>
    (congrArg BitVec.toNat (up.starts (h := h) m l r)).trans (a.start m l r)⟩

theorem Book.grow (a : Book A c L s t) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (room : endAt s j < limitAt s j) (room' : endAt t j < limitAt t j)
    (l : Update s u j 1) (r : Update t v j 1) (cache : Paired M u v) (sub : L ⊆ M)
    (left : Apart A c h s u j) (right : Apart A c h t v j)
    (fresh : ∀ i < c j+1, Cell A (bump c j 1) M u v j (A j+32*i)) :
    Book A (bump c j 1) M u v := by
  refine ⟨a.left.grow lo hi room l,a.right.grow lo hi room' r,cache,?_⟩
  intro k low high i lt
  by_cases eq : k = j
  · subst k
    rw [bump,if_pos rfl] at lt
    exact fresh i lt
  rw [bump,if_neg eq] at lt
  obtain ⟨al,_,_,lim⟩ := a.left.span low high lt
  exact (a.rows k low high i lt).move al lim (by intro m; unfold bump; split <;> omega) sub
    (left k low high eq i lt) (right k low high eq i lt)

#print axioms Keeps.read32
#print axioms Target.move
#print axioms Cell.move
#print axioms Layout.grow
#print axioms Book.grow
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
