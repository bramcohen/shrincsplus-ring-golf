import SignLogRingReadBase2752
import ReaderOwnerRootAt2752
import SignLogA5DescriptorReach2752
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
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (bump beginAt endAt limitAt)
open Signer.OwnerTip (w read small)
open WordMem
variable {h : Height} {s t u : MachineState} {A c d f : ℕ → ℕ}
  {j i k b : ℕ} {B : (ℕ → ℕ) → MachineState → ℕ → ℕ → Prop}
open Uniform2752.Digest (Place)
open Stores.Owner.Heap (Drawn baseAt)
open OwnerMatched (request)
variable {p : Place} {oracle : Hash} {v a z : MachineState} {m n r : ℕ}

def OwnerBorn (oracle : Hash) (p : Place) (h : Height) (A : ℕ → ℕ)
    (L : Finset (Cache.Slot h)) (now : MachineState) (d : ℕ → ℕ)
    (u : MachineState) (j i : ℕ) : Prop :=
  ∃ c : ℕ → ℕ, ∃ s : MachineState, i = c j ∧ d = bump c j 1 ∧
    Retains h A c d s u ∧
    ((1 < j ∧ j < h.count ∧ Fixed h p s ∧
      ∃ a n k r m v, MatchedRow h A c a s j n k r ∧ Drawn c j n ∧
        HT3.Matched.Table s (c j) m ∧ TopHash.slot s = w (A j+32*i) ∧
        HT3.Matched.Record s v (oracle (request s)) m ∧ RowCopy v u (A j+32*i)) ∨
     (h.count ≤ j ∧ Layout h A c s ∧ AtTip h c s j ∧ OfferAt p s ∧ Stores.Menu.High s now ∧
      Cache.RootAt oracle L s u now h.tip (Stores.Owner.Heap.baseAt j) (A j) i))

structure Origins (x : Paid) (h : Height) (A c : ℕ → ℕ) (L : Finset (Cache.Slot h))
    (s : MachineState) : Prop where
  history : ∃ a, Cache.History x.h x.p a L s ∧ OrdinaryRows x a ∧ ∃ d w y u z b, Front x d w y u z a b
  ledger : Ledger h A (OwnerBorn x.h x.p h A L s) c s

variable {x : Paid} {L M : Finset (Cache.Slot h)}

theorem Origins.empty {d₀ w₀ y z₀ b₀ : MachineState} {target : ℕ}
    (front : Front x d₀ w₀ target y z₀ s b₀) (rows : OrdinaryRows x s) : Origins x h A (fun _ => 0) ∅ s :=
  ⟨⟨s,Cache.History.empty x.h x.p s,rows,d₀,w₀,target,y,z₀,b₀,front⟩,Ledger.initial⟩

theorem Origins.growth_high (o : Origins x h A c L s) (g : Cache.Growth x.h x.p L M s t) :
    Stores.Menu.High s t := by
  obtain ⟨a,old,_⟩ := o.history
  intro z hz
  have kept := (g.advance old).copy
  exact (kept.inputs z (.inr (.inr (.inr hz)))).trans
    (old.copy.inputs z (.inr (.inr (.inr hz)))).symm

#print axioms Origins.growth_high

theorem Origins.remap (o : Origins x h A c L s) (g : Cache.Growth x.h x.p L M s t) :
    Ledger h A (OwnerBorn x.h x.p h A M t) c s := by
  intro k lo hi i lt
  obtain ⟨d,u,⟨e,a,id',new,kept,branch⟩,prev⟩ := o.ledger k lo hi i lt
  refine ⟨d,u,⟨e,a,id',new,kept,?_⟩,prev⟩
  rcases branch with inner|⟨low,lay,cut,pos,high,root⟩
  · exact .inl inner
  exact .inr ⟨low,lay,cut,pos,fun z hz =>
    (o.growth_high g z hz).trans (high z hz),root.move g.sub g.keep⟩

theorem Origins.push (o : Origins x h A c L s) (g : Cache.Growth x.h x.p L M s t)
    (next : Ledger h A (OwnerBorn x.h x.p h A M t) d t) : Origins x h A d M t := by
  obtain ⟨a,old,front⟩ := o.history
  exact ⟨⟨a,g.advance old,front⟩,next⟩

theorem Origins.same (o : Origins x h A c L s) (l : Layout h A c s)
    (e : Unchanged s t) (cp : KeptCopy s t) : Origins x h A c L t := by
  have keep : Cache.Keep L s t := Cache.Keep.region L (fun z lo hi => e z (.inl ⟨lo,hi⟩))
  have g : Cache.Growth x.h x.p L L s t := .stay cp keep.body
  exact o.push g (Ledger.move (o.remap g) (Retains.same l e))

theorem Origins.tip
    (o : Origins x h A c L s) (l : Layout h A c s)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) (cut : AtTip h c s j)
    (pos : OfferAt x.p s) (out : Append.BornExtended x.h x.p L M s t u v h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j)) :
    Origins x h A (bump c j 1) M u := by
  obtain ⟨z,y,back,done,result,_⟩ := out.birth.root.history
  have := Stores.Owner.Heap.width h
  have entry := (cut.entry l leaf hi).1
  have keep := Retains.grow l (l.apart cut.space (by omega) hi cut.room entry result)
    (fun i lt => RowCopy.prior (Append.prior entry back done result i lt))
  have g := out.birth.toGrowth
  apply o.push g
  exact Ledger.insert (o.remap g) keep ⟨c,s,rfl,rfl,keep,.inr
    ⟨leaf,l,cut,pos,o.growth_high g,out.birth.root⟩⟩

theorem Origins.deep (o : Origins x h A c L s) (f : Fixed h x.p s)
    (row : MatchedRow h A c a s j n k r) (draw : Drawn c j n)
    (write : ∃ m flag, HT3.Matched.Table s (c j) m ∧
      WriteAt h A c j s u (x.h (request s)) m flag) :
    Origins x h A (bump c j 1) L u := by
  obtain ⟨m,flag,table,d⟩ := write
  have keep := Retains.grow d.layout (d.apart row.space)
    (fun _ lt => RowCopy.prior (d.prior lt))
  have := d.lo
  have := d.hi
  have pos := (d.layout.free d.ptr (by omega) (by omega) d.room).1
  have g : Cache.Growth x.h x.p L L s u := .stay d.copy (d.cache L).body
  apply o.push g
  exact Ledger.insert (o.remap g) keep ⟨c,s,rfl,rfl,keep,.inl
    ⟨d.lo,d.hi,f,a,n,k,r,m,u,row,draw,table,pos,d.out.record,
      ⟨rfl,rfl,rfl,fun _ _ => rfl⟩⟩⟩

#print axioms Origins.remap
#print axioms Origins.push
#print axioms Origins.empty
#print axioms Origins.same
#print axioms Origins.tip
#print axioms Origins.deep
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
end
