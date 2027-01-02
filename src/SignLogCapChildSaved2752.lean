import SignLogCapChildBatchNext2752
import SignOwnerLazyRow
import SignLogCapChildWindow2752
import SignLogCapChildPlaced2752

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
set_option maxHeartbeats 2000000

section
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep)
structure ScanSuffix (value : Nat → Nat → RowLabel) (j n k : Nat)
    (x : RowLabel) (zs : List RowLabel) : Prop where
  seen : k ≤ count n
  len : zs.length = count n-k
  drawnEq : value (source j n) (n/2) = x
  peerEq : ∀ r (hr : r < zs.length), value (peer j n) (k+r) = zs[r]

variable {value : Nat → Nat → RowLabel} {j n k r M m : Nat}
  {xs ys zs : List RowLabel} {x : RowLabel}

theorem ScanSuffix.advance (a : ScanSuffix value j n k x zs) (hr : r < zs.length) :
    ScanSuffix value j n (k+r+1) x (zs.drop (r+1)) := by
  have len := a.len
  refine ⟨by omega,by rw [List.length_drop]; omega,a.drawnEq,?_⟩
  intro q hq
  rw [List.length_drop] at hq
  rw [List.getElem_drop,show k+r+1+q = k+(r+1+q) by omega]
  exact a.peerEq _ (by omega)

def LabelList (value : Nat → Nat → RowLabel) (j : Nat) (xs : List RowLabel) : Prop :=
  ∀ i x, xs[i]? = some x → value j i = x

theorem LabelList.prefixEq (a : LabelList value j xs) (hr : r < (xs.take n).length) :
    value j r = (xs.take n)[r] := by
  have bound := hr
  rw [List.length_take] at bound
  apply a
  rw [List.getElem_take,List.getElem?_eq_getElem (by omega)]

theorem ScanSuffix.fresh (left : LabelList value (2*j) xs) (right : LabelList value (2*j+1) ys)
    (live : m < (disc (sameTag M) xs ys (stopStep xs ys)).length)
    (lo : emitHalfStep (sameTag M) xs ys m ≤ n)
    (hi : n < emitHalfStep (sameTag M) xs ys (m+1)) :
    ∃ x zs, Batch M xs ys m n x zs ∧ ScanSuffix value j n 0 x zs := by
  obtain ⟨x,zs,b,len,h⟩ := Batch.fresh live lo hi
  refine ⟨x,zs,b,by omega,by omega,?_,?_⟩
  · rcases h with ⟨even,hx,_⟩|⟨odd,hx,_⟩
    · rw [source,even,Nat.add_zero]
      exact left _ _ hx
    · rw [source,odd]
      exact right _ _ hx
  · intro r hr
    rcases h with ⟨even,_,rfl⟩|⟨odd,_,rfl⟩
    · rw [peer,even,Nat.zero_add]
      exact right.prefixEq hr
    · rw [peer,odd,Nat.zero_add]
      exact left.prefixEq hr
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket (Record)
open Alias29.U2752.LogHeads.Bucket.Site (fixedAddr)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (word)
structure ScanData {H : Nat} (L : Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout H) (occ depth modulus : Nat → Nat)
    (value : Nat → Nat → RowLabel) (s : MachineState) (j n k m i : Nat)
    (x : RowLabel) (zs : List RowLabel) : Prop where
  low : 2 ≤ j
  high : j < 64
  root : s.getReg .x6 = 0x101040
  pass : s.getReg .x7 = 0
  left : word s (framePtr j) 16 = framePtr (2*j)
  step : (word s (framePtr j) 24).toNat = n
  active : L.Window s (source j n) (n/2+1)
  other : L.Window s (peer j n) (count n)
  drawnCount : occ (source j n) = n/2+1
  peerCount : occ (peer j n) = count n
  drawnDepth : depth (source j n) = i
  peerDepth : depth (peer j n) = i
  drawnMod : modulus (source j n) = m
  peerMod : modulus (peer j n) = m
  filled : L.Filled occ depth modulus value s
  suffix : ScanSuffix value j n k x zs

variable {H j n k m i : Nat} {L : Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout H} {occ depth modulus : Nat → Nat}
  {value : Nat → Nat → RowLabel} {s u : MachineState} {x : RowLabel} {zs : List RowLabel}

theorem ScanData.row (b : ScanData L occ depth modulus value s j n k m i x zs) :
    Row s j n k :=
  Layout.installedRow b.low b.high b.root b.pass b.left b.step b.active b.other b.suffix.seen

theorem ScanData.inputs (b : ScanData L occ depth modulus value s j n k m i x zs) :
    Tagged s j n k m x zs ∧ Held (L.used occ) s i (drawn s j n) ∧
    Record s (drawn s j n) x ∧
    ∀ r (hr : r < zs.length), Held (L.used occ) s i (partner s j n (k+r)) ∧
      Record s (partner s j n (k+r)) zs[r] :=
  b.filled.row b.row b.active.baseEq b.other.baseEq (by rw [b.drawnCount]; omega)
    b.peerCount.ge b.drawnDepth b.peerDepth b.drawnMod b.peerMod
    b.suffix.drawnEq b.suffix.len b.suffix.peerEq

theorem ScanData.move (b : ScanData L occ depth modulus value s j n k m i x zs)
    (mem : ∀ z, z ≠ framePtr j+24 → u.getMem z = s.getMem z) :
    L.Filled occ depth modulus value u := by
  apply b.filled.fixed
  intro z hz
  apply mem
  intro eq
  have hj := b.high
  have addr := frame_nat (j := j) (by omega)
  have off : (24 : Word).toNat = 24 := rfl
  unfold fixedAddr at hz
  rw [eq,BitVec.toNat_add_of_lt (by omega)] at hz
  omega
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (loc word)
variable {l : OwnerOffer.Tree} {entry s t u : MachineState} {j n k m i : Nat}
  {x y : RowLabel} {ys rest : List RowLabel} {P : Word → Prop} {hdr pos : Word}

open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep)
variable {us vs result : List RowLabel} {cap p : Nat}

variable {H : Nat} {L : Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout H} {occ depth modulus : Nat → Nat}
  {values : Nat → Nat → RowLabel}

theorem ScanData.hit (b : ScanData L occ depth modulus values s j n k m i x ys)
    (a : AtRow (siteHeight l) s t j n k) (h : Hash)
    (batch : Batch m us vs p n x ys)
    (eq : result = ((disc (sameTag m) us vs (stopStep us vs)).take cap).map (joinValue h hdr pos))
    (live : p < result.length)
    (head : ys.filter (sameTag m x) = y :: rest)
    (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK h entry s)
    (header : s.getMem (framePtr j+32) = hdr) (position : s.getMem 0x2008 = pos) :
    ∃ u r, r < ys.length ∧ (ys.drop (r+1)).filter (sameTag m x) = rest ∧
      Prefix SignerLog.image h ownerStop t u (4*r+22) ∧ u.pc = loc l.seek 90 ∧
      u.getReg .x4 = framePtr j ∧ word u (framePtr j) 24 = atByte n ∧
      word u (framePtr j) 28 = partner s j n (k+r+1) ∧
      ChildReady u ∧ Frozen entry u ∧ CacheOK h entry u ∧ ControlMemory s u ∧
      Held (L.used occ) u i (u.getReg .x17) ∧ Held (L.used occ) u i (u.getReg .x18) ∧
      (∀ z, z ≠ framePtr j+24 → u.getMem z = s.getMem z) ∧
      RegsPreserved (.x1 :: TopSeek.scratch) s u ∧
      Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.decoded (h (OwnerMatched.request u)) =
        result[p] ∧ emitHalfStep (sameTag m) us vs (p+1) = n+1 ∧
      L.Filled occ depth modulus values u ∧
      ScanSuffix values j n (k+r+1) x (ys.drop (r+1)) ∧
      (p+1 < result.length → Batch m us vs (p+1) n x (ys.drop (r+1))) := by
  obtain ⟨tags,draw,active,other⟩ := b.inputs
  obtain ⟨u,r,hr,tail,run,pc,node,step,cur,ru,fu,cu,ctrl,left,right,mem,regs,reply,atStep,next⟩ :=
    a.batchHit b.row h b.low tags batch eq live head (L.used_pool occ)
      ready fr cache header position draw active other
  exact ⟨u,r,hr,tail,run,pc,node,step,cur,ru,fu,cu,ctrl,left,right,mem,regs,reply,atStep,
    b.move mem,b.suffix.advance hr,next⟩

theorem ScanData.miss (b : ScanData L occ depth modulus values s j n k m i x ys)
    (a : AtRow (siteHeight l) s t j n k) (h : Hash)
    (batch : Batch m us vs p n x ys)
    (empty : ys.filter (sameTag m x) = [])
    (parent : L.Window s j p) (room : p < L.cap j)
    (left : LabelList values (2*j) us) (right : LabelList values (2*j+1) vs) :
    ∃ u, Prefix SignerLog.image h ownerStop t u (4*(count n-k)+36) ∧ u.pc = l.seek ∧
      u.getReg .x4 = framePtr (source j (n+1)) ∧
      word u (framePtr j) 24 = atByte (n+1) ∧ word u (framePtr j) 28 = 0 ∧
      (∀ z, z ≠ framePtr j+24 → u.getMem z = s.getMem z) ∧
      RegsPreserved (.x1 :: TopSeek.scratch) s u ∧ L.Filled occ depth modulus values u ∧
      ∃ x' zs, Batch m us vs p (n+1) x' zs ∧ ScanSuffix values j (n+1) 0 x' zs := by
  obtain ⟨u,run,pc,node,step,cur,mem,regs⟩ :=
    a.filteredMiss b.row h b.low b.inputs.1 empty (parent.room room)
  exact ⟨u,run,pc,node,step,cur,mem,regs,b.move mem,
    ScanSuffix.fresh left right batch.live batch.prior (batch.advance empty)⟩
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (ExtensionMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert renaming Layout → ChildLayout
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Entry)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Signer.OwnerTip (w)
open TopSeek (word)
structure SavedIndex {H : Nat} (L : ChildLayout H) (s : MachineState) (j n k : Nat) : Prop where
  step : (word s (framePtr j) 24).toNat = n
  cursor : word s (framePtr j) 28 = w (L.slot (peer j n) k)

variable {H i j k m n r : Nat} {s t u : MachineState} {L : ChildLayout H}
    {occ depth modulus : Nat → Nat} {values : Nat → Nat → RowLabel}
    {l : OwnerOffer.Tree} {p : Word} {x : RowLabel} {zs : List RowLabel}

theorem partner_slot (b : L.Window s (peer j n) r) :
    partner s j n k = w (L.slot (peer j n) k) := by
  rw [partner,record,b.baseEq,atByte,w,← BitVec.ofNat_add]
  rfl

theorem ScanData.save (b : ScanData L occ depth modulus values s j n k m i x zs)
    (step : word t (framePtr j) 24 = atByte n)
    (cur : word t (framePtr j) 28 = partner s j n (k+r+1)) :
    SavedIndex L t j n (k+r+1) := by
  have small := b.row.small
  exact ⟨by rw [step,atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)],
    cur.trans (partner_slot b.other)⟩

theorem SavedIndex.append (b : SavedIndex L s j n k) (hi : j < 128)
    (ptr : s.getReg .x4 = framePtr j) (valid : Entry p) (writes : ExtensionMemory s t p) :
    SavedIndex L t j n k := by
  have addr := frame_nat hi
  have off : (24 : Word).toNat = 24 := rfl
  have atCursor : (framePtr j+24).toNat = (framePtr j).toNat+24 :=
    BitVec.toNat_add_of_lt (by omega)
  have keep := writes.frames valid (framePtr j+24) (by omega) (by omega)
    (by rw [ptr]; simp)
  have fields (q : Nat) (hq : q = 24 ∨ q = 28) :
      word t (framePtr j) q = word s (framePtr j) q := by
    have align : alignToDword (BitVec.ofNat 64 q) = 24 := by rcases hq with rfl|rfl <;> rfl
    rw [word,word,align,keep]
  exact ⟨by rw [fields 24 (by decide),b.step],(fields 28 (by decide)).trans b.cursor⟩

theorem ScanData.pending (b : ScanData L occ depth modulus values s j n k m i x zs)
    (a : SavedIndex L s j n k) (g : Hash) (pc : s.pc = l.seek)
    (ptr : s.getReg .x4 = framePtr j) (parent : L.Window s j (occ j)) (room : occ j < L.cap j) :
    ∃ t, Prefix SignerLog.image g ownerStop s t 15 ∧ AtRow (siteHeight l) s t j n k :=
  b.row.pendingLog g b.low pc ptr (parent.room room) (a.cursor.trans (partner_slot b.other).symm)
end

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
