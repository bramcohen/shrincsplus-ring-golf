import SignLogA5LiveScan2752
import SignCachedParent

/-! See SignLogA5OfferReads2752.md. -/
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

open PathWire (profile owner observed follow)
open OwnerPath (top chosen sibling)
open Reveal.Opening (Row half quarter)
open Attached.Route (height)
variable {K : Fin 4} {r : ℕ} {p : Paid}

def Fit (s : MachineState) (x : Word) :=
  HT3.value (s.getMem x) (s.getMem (x+8)) < 131 * 2^120

def Values (h : Height) (A c : ℕ → ℕ) (s : MachineState) :=
  ∀ j, 1 ≤ j → j < 2*h.count → ∀ i < c j, Fit s (w (A j+32*i))

theorem valuesEmpty (h : Height) (A : ℕ → ℕ) (s : MachineState) :
    Values h A (fun _ => 0) s :=
  fun _ _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)

private theorem next8 (b : ℕ) : w b+8 = w (b+8) := by
  unfold w
  rw [BitVec.ofNat_add]
  rfl

theorem Book.values (a : Book A c L s t) (ok : Values h A c s) : Values h A c t := by
  intro j lo hi i lt
  have cell := a.rows j lo hi i lt
  have old := ok j lo hi i lt
  unfold Fit at old ⊢
  rw [next8] at old ⊢
  rw [cell.low,cell.high]
  exact old

theorem Values.transport (ok : Values h A c s) (a : Layout h A c s)
    (keep : Unchanged s t) : Values h A c t := by
  intro j lo hi i lt
  obtain ⟨_,min,_,lim⟩ := a.span lo hi lt
  have old := ok j lo hi i lt
  unfold Fit at old ⊢
  rw [next8] at old ⊢
  rw [keep _ (by rw [small (by omega)]; omega),keep _ (by rw [small (by omega)]; omega)]
  exact old

theorem Values.grow (ok : Values h A c s) (other : Apart A c h s t j)
    (same : ∀ i < c j, PathWire.words t (w (A j+32*i)) = PathWire.words s (w (A j+32*i)))
    (fresh : Fit t (w (A j+32*c j))) : Values h A (bump c j 1) t := by
  intro k lo hi i lt
  by_cases eq : k = j
  · subst k
    rw [bump,if_pos rfl] at lt
    by_cases old : i < c j
    · have e := same i old
      simp only [PathWire.words,Prod.mk.injEq] at e
      rw [Fit,e.1,e.2]
      exact ok _ lo hi i old
    rw [show i = c j by omega]
    exact fresh
  rw [bump,if_neg eq] at lt
  have keep := other k lo hi eq i lt
  have old := ok k lo hi i lt
  unfold Fit at old ⊢
  rw [next8] at old ⊢
  have x : t.getMem (w (A k+32*i)) = s.getMem (w (A k+32*i)) := keep 0 (by decide)
  have y : t.getMem (w (A k+32*i+8)) = s.getMem (w (A k+32*i+8)) := keep 1 (by decide)
  rw [x,y]
  exact old

theorem Values.tip (ok : Values h A c s) (a : Layout h A c s)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) (ready : AtTip h c s j)
    {q : Hash} (out : Signer.OwnerMenu.Result q s u t h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j)) :
    Values h A (bump c j 1) t := by
  have lo : 1 ≤ j := by omega
  have entry := (ready.entry a leaf hi).1
  refine ok.grow (a.apart ready.space lo hi ready.room entry out) ?_ out.root.value_lt
  intro i lt
  have := entry.apart
  have := entry.room
  have := entry.list_lo
  have keep (k : ℕ) (hk : k = 0 ∨ k = 8) :
      t.getMem (w (A j+32*i+k)) = s.getMem (w (A j+32*i+k)) := by
    have atWord : (w (A j+32*i+k)).toNat = A j+32*i+k := small (by omega)
    refine out.frame _ (entry.outside _ (by omega)) (by omega) (.inl (by omega)) ?_
    intro m hit
    obtain ⟨min,max,stride,_⟩ := Signer.OwnerTip.search_found hit
    omega
  rw [PathWire.words,PathWire.words,next8]
  exact Prod.ext (keep 0 (.inl rfl)) (keep 8 (.inr rfl))

#print axioms valuesEmpty
#print axioms Book.values
#print axioms Values.transport
#print axioms Values.grow
#print axioms Values.tip
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
