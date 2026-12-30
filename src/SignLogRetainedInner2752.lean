import SignLogRetainedOwnerRead2752

/-! See SignLogRetainedOwnerRead2752.md. -/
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
open Stores.Owner.LogRows (JoinHeaders rows)
open HT3.Matched (Table Record)
variable {ptr : Word}

theorem InnerRead.ofWrite (row : MatchedRow h A c a s j n k r)
    (f : Fixed h p s) (lo : 1 < j) (hi : j < h.count)
    (draw : Drawn c j n) (table : Table s (c j) m)
    (pos : TopHash.slot s = w b) (wr : Record s v (oracle (request s)) m)
    (keep : Retains h A c d s t) (copy : RowCopy v t b)
    (al : b%8 = 0) (max : b+32 ≤ 0x800000) : InnerRead oracle p h t j (w b) := by
  obtain ⟨_,_,l,g⟩ := row.layout.operands row.hit lo hi draw
  have links : Lower.children t (w b) = (s.getReg .x17,s.getReg .x18) := by
    rw [copy.children al max,← pos]
    change ((extractWord32 (v.getMem (TopHash.slot s+16)) 0).zeroExtend 64,
      (extractWord32 (v.getMem (TopHash.slot s+16)) 1).zeroExtend 64) = _
    rw [wr.left,wr.right,l.round row.layout (by omega) (by omega),
      g.round row.layout (by omega) (by omega)]
  obtain ⟨lv,ls⟩ := keep.operand row.layout l (by omega) (by omega)
  obtain ⟨rv,rs⟩ := keep.operand row.layout g (by omega) (by omega)
  have packed : packCell t (w b) = packCell v (TopHash.slot s) := by
    rw [pos,copy.packed]
  refine ⟨?_,⟨s,v,m,?_,?_,?_,wr,packed⟩,?_⟩
  · rw [links]
    exact ls.trans ((row.stamps lo hi draw).trans rs.symm)
  · rw [TopHash.header,row.hit.ptr]
    exact f.headers j (by omega) hi
  · simp [w,← f.tree]
  · rw [childValues,links]
    change (packCell s (s.getReg .x17),packCell s (s.getReg .x18)) =
      (packCell t (s.getReg .x17),packCell t (s.getReg .x18))
    rw [lv,rv]
  · have eq := (readFields wr rfl pos al max).2.2.1
    rw [packed,copy.stamped al max,stampSlot v al max,← row.modKey f lo hi table]
    exact ⟨_,recordParent wr,eq⟩

variable {x : Paid} {L : Finset (Cache.Slot h)}

theorem Origins.inner (o : Origins x h A c L t) (lay : Layout h A c t)
    (lo : 1 ≤ j) (hi : j < h.count) (atSlot : At A c j ptr) :
    InnerRead x.h x.p h t j ptr := by
  obtain ⟨i,lt,rfl⟩ := atSlot
  obtain ⟨al,_,_,max⟩ := lay.span lo (by omega) lt
  obtain ⟨d,u,born,after⟩ := o.ledger j lo (by omega) i lt
  obtain ⟨e,s,rfl,rfl,keep,branch⟩ := born
  rcases branch with ⟨deep,_,f,a,n,k,r,m,v,row,draw,table,pos,wr,copy⟩|tip
  · have fresh : e j < bump e j 1 j := by rw [bump,if_pos rfl]; omega
    exact InnerRead.ofWrite row f deep hi draw table pos wr (keep.trans after)
      (copy.trans (after.copy j lo (by omega) _ fresh)) al max
  · exact False.elim (Nat.not_le.mpr hi tip.1)

#print axioms InnerRead.ofWrite
#print axioms Origins.inner
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
end
