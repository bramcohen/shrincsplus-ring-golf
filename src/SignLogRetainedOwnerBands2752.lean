import SignLogRetainedOwnerPath2752

/-! See SignLogRetainedOwnerPath2752.md. -/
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
open PathWire (profile owner observed)
open OwnerPath (top chosen sibling)
open Attached.Route (height)
open Verifier.PathBudget (width repeats start)
open Verifier.Descriptors (profileIndex)
variable {K : Fin 4} {m R : ℕ} {x : Paid} {L : Finset (Cache.Slot h)}
variable {entry call ringState out : MachineState} {r : Retained x entry call ringState s out}
open Stores.Owner.LogRows (rootTag)

def ownerMod (K : Fin 4) (m : ℕ) := Wire.pathMod K ⟨m%36,Nat.mod_lt _ (by decide)⟩

theorem ownerEnds : ∀ K : Fin 4, ownerMod K 0 = 256 ∧
    ownerMod K (OwnerPath.top (PathWire.owner K)) = 128 ∧ rowKey (routeHeight K) 1 = 128 := by
  decide +kernel

-- SignLogOwnerBandDepth2752.md
private theorem bandDepth {d m i b : Nat} {rs : List Stores.Owner.Row} {ms : List Nat}
    (size : rs.length = d+m+2) (off : i < b*2^d) :
    Stores.Owner.LogRows.JoinHeaders.header rs b (b*2^d+i) = Stores.Owner.LogRows.JoinHeaders.initialWord (m+1) + Stores.atByte (i*65536) ∧
      Stores.Owner.Heap.rowModulus ms b (b*2^d+i) = Stores.Owner.Heap.rowModulus ms b (b*2^d) := by
  induction d generalizing b rs ms with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at off ⊢
    cases rs with
    | nil => exact (Nat.succ_ne_zero _ size.symm).elim
    | cons r rs =>
      have len : rs.length = m+1 := by
        rw [Nat.zero_add] at size
        exact Nat.succ.inj size
      have hi : b+i < 2*b := by rw [Nat.two_mul]; exact Nat.add_lt_add_left off _
      have lo : b < 2*b := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi
      constructor
      · rw [Stores.Owner.LogRows.JoinHeaders.header,if_pos hi,len,Nat.add_sub_cancel_left]
      · cases ms with
        | nil => rfl
        | cons x xs => rw [Stores.Owner.Heap.rowModulus,Stores.Owner.Heap.rowModulus,if_pos hi,if_pos lo]
  | succ d ih =>
    rw [show b*2^(d+1) = 2*b*2^d by rw [Nat.pow_succ,← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]] at off ⊢
    have le : 2*b ≤ 2*b*2^d := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos d)
    cases rs with
    | nil => exact (Nat.succ_ne_zero _ size.symm).elim
    | cons r rs =>
      have len : rs.length = d+m+2 := by
        rw [Nat.succ_add] at size
        exact Nat.succ.inj size
      have skip : ¬ 2*b*2^d+i < 2*b := Nat.not_lt_of_ge (Nat.le_trans le (Nat.le_add_right _ _))
      rw [Stores.Owner.LogRows.JoinHeaders.header,if_neg skip]
      refine ⟨(ih (ms := ms) len off).1,?_⟩
      cases ms with
      | nil => rfl
      | cons x xs =>
        rw [Stores.Owner.Heap.rowModulus,Stores.Owner.Heap.rowModulus,if_neg skip,if_neg (Nat.not_lt_of_ge le)]
        exact (ih (ms := xs) len off).2

private theorem bandCases : ∀ K : Fin 4, ∀ m : Fin 5, m.val < OwnerPath.top (PathWire.owner K) →
    let d := OwnerPath.top (PathWire.owner K) - m.val
    (Stores.Owner.LogRows.rows (routeHeight K)).length = d+m.val+2 ∧
      2^d ≤ 32 ∧ rowKey (routeHeight K) (2^d) = ownerMod K m.val := by
  decide +kernel

private theorem bandWord {i m : Nat} (hi : i < 32) (hm : m < 5) :
    Stores.Owner.LogRows.JoinHeaders.initialWord (m+1) + Stores.atByte (i*65536) = mergeHeader 6 0 i m := by
  unfold Stores.Owner.LogRows.JoinHeaders.initialWord Stores.atByte mergeHeader
  rw [Nat.add_sub_cancel,Nat.mod_eq_of_lt (show i < 4096 from Nat.lt_of_lt_of_le hi (by decide)),
    Nat.mod_eq_of_lt (show m < 32 from Nat.lt_of_lt_of_le hm (by decide)),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hi)) _)
        (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hm))) (by decide)),← BitVec.ofNat_add]
  change BitVec.ofNat 64 (2^28*m + 1536 + i*65536) =
    BitVec.ofNat 64 (1536 + i*65536 + m*2^28)
  rw [Nat.add_assoc,Nat.add_comm (2^28*m),Nat.mul_comm (2^28) m]

#print axioms bandDepth
#print axioms bandCases
#print axioms bandWord

theorem ownerBands (K : Fin 4) : ∀ m : Fin 5, m.val < OwnerPath.top (PathWire.owner K) →
    ∀ i : Fin (2^(OwnerPath.top (PathWire.owner K)-m.val)),
      let j := 2^(OwnerPath.top (PathWire.owner K)-m.val) + i.val
      ownerHeader (routeHeight K) j = mergeHeader 6 0 i.val m.val ∧
      rowKey (routeHeight K) j = ownerMod K m.val := by
  intro m hm i
  obtain ⟨size,hi,first⟩ := bandCases K m hm
  have off : i.val < 1*2^(OwnerPath.top (PathWire.owner K)-m.val) := by rw [Nat.one_mul]; exact i.isLt
  obtain ⟨head,key⟩ := bandDepth (ms := Stores.Owner.moduli (routeHeight K)) size off
  rw [Nat.one_mul] at head key
  constructor
  · exact head.trans (bandWord (Nat.lt_of_lt_of_le i.isLt hi) m.isLt)
  · unfold rowKey at first ⊢
    rw [key]
    exact first

theorem paidBands (x : Paid) (lt : m < OwnerPath.top (PathWire.owner (profile x.p))) :
    ownerHeader (height x.p) (paidRow x (m+1)) = mergeHeader 6 0 (x.rowIndex / 2^(m+1)) m ∧
    rowKey (height x.p) (paidRow x (m+1)) = ownerMod (profile x.p) m := by
  have bound : x.rowIndex < 2^(OwnerPath.top (PathWire.owner (profile x.p))+1) := PathWire.owner_bound x.a (profile x.p)
  have offset := ownerOffset (m := m+1) bound (by omega)
  have := (routeFacts (profile x.p)).1
  rw [show OwnerPath.top (PathWire.owner (profile x.p))+1-(m+1) = OwnerPath.top (PathWire.owner (profile x.p))-m by omega] at offset
  rw [← routeHeight_eq,paidRow,ownerIndex,
    show OwnerPath.top (PathWire.owner (profile x.p))+1-(m+1) = OwnerPath.top (PathWire.owner (profile x.p))-m by omega]
  exact ownerBands (profile x.p) ⟨m,by omega⟩ lt ⟨_,offset⟩

theorem ownerLocation (r : Retained x entry call ringState s out) :
    w (Packets.pos x.p) = BitVec.ofNat 64 (Verifier.OwnerRoot.location r.a).val := by
  unfold Verifier.OwnerRoot.location Verifier.RingDigits.positions
  rw [r.place]
  simp only [Packets.pos,w,Nat.mul_comm]

theorem ownerShift (x : Paid) (m : ℕ) :
    (HT3.word x.rowIndex >>> m).toNat = x.rowIndex / 2^m := by
  have bound : x.rowIndex < 2^(OwnerPath.top (PathWire.owner (profile x.p))+1) := PathWire.owner_bound x.a (profile x.p)
  have := (routeFacts (profile x.p)).1
  have small : x.rowIndex < 2^64 := bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [BitVec.toNat_ushiftRight,HT3.word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
    Nat.shiftRight_eq_div_pow]

theorem ownerRaw (r : Retained x entry call ringState s out)
    (lt : m < OwnerPath.top (PathWire.owner (profile x.p))) :
    rawPair r 0 (r.nodes 0) (Verifier.LoadedPath.direction r.a) m =
      childValues s (chosen x.rowIndex (m+1) (observed (profile x.p) x.rowIndex s)) := by
  have := (routeFacts (profile x.p)).1
  rw [childValues,PathWire.observed_next lt,rawPair,r.ownerDir]
  let ps := observed (profile x.p) x.rowIndex s
  change Verifier.Last.ordered (HT3.word x.rowIndex >>> m)
    (packCell s (chosen x.rowIndex m ps))
    (BitVec.ofNat 128 (readSibling s (sibling x.rowIndex m ps))) = _
  rw [pack_read,Verifier.Last.ordered,chosen,sibling,OwnerPath.bit]
  by_cases e : HT3.word x.rowIndex &&& HT3.word (2^m) = 0
  · simp only [if_pos e,if_pos ((mask_zero (HT3.word x.rowIndex) m (by omega)).mp e)] <;> rfl
  · simp only [if_neg e,if_neg (mt (mask_zero (HT3.word x.rowIndex) m (by omega)).mpr e)] <;> rfl

theorem OwnerView.ring (view : OwnerView x A c L s) (eq : h = height x.p)
    (r : Retained x entry call ringState s out) (m : ℕ) (lt : m < repeats (profileIndex r.a) 0) :
    let dir := Verifier.LoadedPath.direction r.a
    PairWriteAt x.h (mergeHeader 6 0 ((dir >>> m).toNat / 2) m)
      (BitVec.ofNat 64 (Verifier.OwnerRoot.location r.a).val)
      (rawPair r 0 (r.nodes 0) dir m) (r.nodes 0 (m+1)) := by
  rw [r.idx,(routeFacts _).2.2.2.1] at lt
  have wr := (view.parent eq lt).merge
  rw [eq,(paidBands x lt).1,ownerLocation r] at wr
  dsimp only
  rw [ownerRaw r lt,r.ownerDir,ownerShift,Nat.div_div_eq_div_mul,← pow_succ]
  exact wr

#print axioms ownerEnds
#print axioms ownerBands
#print axioms paidBands
#print axioms ownerLocation
#print axioms ownerShift
#print axioms ownerRaw
#print axioms OwnerView.ring
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
end
