import SignLogRetainedLedger2752
import SignLogA5IndexedSave2752

/-! See SignLogRetainedOwner2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (bump beginAt endAt limitAt)
open Signer.OwnerTip (w read small)
open WordMem
variable {h : Height} {s t u : MachineState} {A c d f : ℕ → ℕ}
  {j i k b : ℕ} {B : (ℕ → ℕ) → MachineState → ℕ → ℕ → Prop}
open Uniform2752.Digest (Place)
open Stores.Owner.Heap (Drawn baseAt)
open Signer (OwnerMenu OwnerTip)
open OwnerMatched (request)
variable {p : Place} {oracle : Hash} {v a z : MachineState} {m n r : ℕ}

def OwnerBorn (oracle : Hash) (p : Place) (h : Height) (A d : ℕ → ℕ)
    (u : MachineState) (j i : ℕ) : Prop :=
  ∃ c : ℕ → ℕ, ∃ s : MachineState, i = c j ∧ d = bump c j 1 ∧
    Retains h A c d s u ∧
    ((1 < j ∧ j < h.count ∧ Fixed h p s ∧
      ∃ a n k r m v, MatchedRow h A c a s j n k r ∧ Drawn c j n ∧
        HT3.Matched.Table s (c j) m ∧ TopHash.slot s = w (A j+32*i) ∧
        HT3.Matched.Record s v (oracle (request s)) m ∧ RowCopy v u (A j+32*i)) ∨
     (h.count ≤ j ∧ Layout h A c s ∧ AtTip h c s j ∧ OfferAt p s ∧
      ∃ z v, OwnerMenu.Back oracle s z v h.tip (baseAt j) (A j) i ∧
        OwnerTip.Done v u h.tip (baseAt j) (A j) i ∧
        OwnerMenu.Result oracle s z u h.tip (baseAt j) (A j) i))

def Origins (oracle : Hash) (p : Place) (h : Height) (A c : ℕ → ℕ) (s : MachineState) :=
  Ledger h A (OwnerBorn oracle p h A) c s

theorem Origins.empty : Origins oracle p h A (fun _ => 0) s :=
  Ledger.initial

theorem Origins.same (o : Origins oracle p h A c s) (l : Layout h A c s)
    (e : Unchanged s t) : Origins oracle p h A c t :=
  Ledger.move o (Retains.same l e)

theorem Origins.tip {L : Finset (Cache.Slot h)}
    (o : Origins oracle p h A c s) (l : Layout h A c s)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) (cut : AtTip h c s j)
    (pos : OfferAt p s) (out : Append.Extended oracle L s t u v h.tip (baseAt j) (A j) (c j)) :
    Origins oracle p h A (bump c j 1) u := by
  obtain ⟨z,y,back,done,result⟩ := out.history
  have := Stores.Owner.Heap.width h
  have entry := (cut.entry l leaf hi).1
  have keep := Retains.grow l (l.apart cut.space (by omega) hi cut.room entry result)
    (fun i lt => RowCopy.prior (Append.prior entry back done result i lt))
  exact Ledger.insert o keep ⟨c,s,rfl,rfl,keep,.inr
    ⟨leaf,l,cut,pos,z,y,back,done,result⟩⟩

theorem Origins.deep (o : Origins oracle p h A c s) (f : Fixed h p s)
    (row : MatchedRow h A c a s j n k r) (draw : Drawn c j n)
    (write : ∃ m flag, HT3.Matched.Table s (c j) m ∧
      WriteAt h A c j s u (oracle (request s)) m flag) :
    Origins oracle p h A (bump c j 1) u := by
  obtain ⟨m,flag,table,d⟩ := write
  have keep := Retains.grow d.layout (d.apart row.space)
    (fun _ lt => RowCopy.prior (d.prior lt))
  have := d.lo
  have := d.hi
  have pos := (d.layout.free d.ptr (by omega) (by omega) d.room).1
  exact Ledger.insert o keep ⟨c,s,rfl,rfl,keep,.inl
    ⟨d.lo,d.hi,f,a,n,k,r,m,u,row,draw,table,pos,d.out.record,
      ⟨rfl,rfl,rfl,fun _ _ => rfl⟩⟩⟩

#print axioms Origins.empty
#print axioms Origins.same
#print axioms Origins.tip
#print axioms Origins.deep
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
end
