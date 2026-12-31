import SignLogCapResident2752
import SignLogCapTailWord2752

/-! See docs/reduction/SignLogCapForest2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree Entry)
open Signer.Scan.PathWire (owner profile)
open Signer.Scan.OwnerPath (top)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def Forest (P : Word → Prop) (s : MachineState) (j : Nat) (ps : Fin 128 → List Word) :=
  ∀ i, ∀ q ∈ ps i, EntryTree s j q ∧ Allocated P s j q

structure Planted (P : Word → Prop) (l : Tree) (p : Place) (s : MachineState) (b : Bool)
    (xs : List RowLabel) (base : Word) (ps : Fin 128 → List Word) (ends : Fin 128 → Word) : Prop where
  ptr : Append.pointer s ((Site.owner l).childFrame b + 8) = base
  bank : Bank (.owner l) s base (rowTag 0) ps ends xs
  trees : Forest P s (top (Signer.Scan.PathWire.owner (profile p))) ps
  cells : ∀ i, LinkCell P (ends i)

variable {P : Word → Prop} {s t : MachineState} {l : Tree} {p : Place}
    {b : Bool} {xs : List RowLabel} {base x : Word} {ps : Fin 128 → List Word}
    {ends : Fin 128 → Word} {j : Nat}

theorem Fixed.framePool (a : Fixed s t) (pool : Pool P) : TreeFrame P s t := by
  have keep (q : Word) (hq : P q) (i : Word) (hi : i.toNat ≤ 16) :
      t.getMem (q+i) = s.getMem (q+i) := by
    have e := pool.entry q hq
    unfold Entry at e
    apply a
    right; right; right
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  exact ⟨fun q range => a q (by unfold fixedAddr; omega),
    fun q hq => a q (.inr (.inr (.inr (pool.entry q hq).1))),
    fun q hq => keep q hq 8 (by decide),fun q hq => keep q hq 16 (by decide)⟩

theorem Forest.move (a : Forest P s j ps) (frame : TreeFrame P s t) : Forest P t j ps :=
  fun i q hq => frame.move (a i q hq).1 (a i q hq).2

theorem Forest.add (a : Forest P s j ps) (frame : TreeFrame P s t) (k : Fin 128)
    (tree : EntryTree s j x) (area : Allocated P s j x) : Forest P t j (added ps k x) := by
  intro i q hq
  unfold added at hq
  split at hq
  · rcases List.mem_append.mp hq with old|last
    · exact a.move frame k q old
    · rw [List.mem_singleton.mp last]
      exact frame.move tree area
  · exact a.move frame i q hq

theorem Planted.resident (a : Planted P l p s b xs base ps ends) : Resident l p s b xs :=
  ⟨base,ps,ends,a.ptr,a.bank,fun i q hq => (a.trees i q hq).1⟩

theorem Planted.move (a : Planted P l p s b xs base ps ends) (pool : Pool P)
    (out : Boundary (.owner l) s t) (fixed : Fixed s t) : Planted P l p t b xs base ps ends := by
  refine ⟨?_,a.bank.move out.high,a.trees.move (fixed.framePool pool),a.cells⟩
  have ptr := a.ptr
  unfold Append.pointer at ptr ⊢
  rw [WordMem.getWord32_eq,out.keep _ (by unfold Site.safe; cases l <;> cases b <;> decide) (by cases l <;> cases b <;> decide)]
  rw [WordMem.getWord32_eq] at ptr
  exact ptr

end Alias29.U2752.LogHeads.Bucket.Site
