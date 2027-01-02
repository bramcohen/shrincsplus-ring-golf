import SignLogRingReadBits2752
import SignLogRingReadRoute2752
import SignLogRingReadTrace2752
import SignLogRingReadLine2752
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

namespace RowRead
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Accepted)
open Verifier.Unary (Node)
open Verifier.Descriptors (profileIndex)
variable {A : Accepted} {h : Hash} {sig : Wire.Sig2752 (profileIndex A)}

open Stores.RingMeta (position bits reduce item Ordinary read_pair read_digits)
open Attached.Route (height)
open RingRows (Frame Safe addr degree)
open RingRows.Twin (initial)
open RingRows.LogCharge (siblingTag guardTag)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {x : Paid} {d w z s i a b u d₀ w₀ z₀ : MachineState} {y : ℕ}

theorem ownerSeed (r : Retained x d₀ w₀ z₀ s i) (f : Front x d w y u z a b)
    (launch : Launch x d w) : (z.getMem 4368).toNat = Forward.seed r.a := by
  have paid := x.paying
  have base := (paid.keep .x2 (by decide)).trans x.scan.target.state
  have word : x.t.getMem 4160 = x.a.extractLsb' 0 64 := by
    rw [paid.memory]
    exact (LogCap.call x.scan).answer x.a 0 (by decide)
  obtain ⟨v,prior,_⟩ := Stores.to_attached paid.pc base
  have row := (PathWire.owner_words paid.pc base prior paid.args word).2
  rw [Stores.attached_eq paid.pc base prior] at row
  rw [f.ring.fields 4368 (.inl (by decide)),Stores.attached_eq' paid.pc base launch.decode,row]
  change (BitVec.ofNat 64 x.rowIndex).toNat = _
  rw [r.rowSeed,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt ((Forward.seed_small _).trans (by decide : 64 < 2^64))

theorem depth_eq (r : Retained x d₀ w₀ z₀ s i) :
    Forward.depth r.a = (height x.p).value.toNat := by
  unfold Forward.depth Verifier.RingDigits.positions
  rw [r.place]
  dsimp only
  unfold Alias29.Images.Fields.height height
  split_ifs <;> rfl

theorem ownIndex (z : MachineState) (m : ℕ) : position z m = Forward.ownIndex z m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [position,Forward.ownIndex,ih,ringBits]
    rfl

theorem metaWord (r : Retained x d₀ w₀ z₀ s i) (f : Front x d w y u z a b)
    (launch : Launch x d w) (j : ℕ) (hi : j < 46) :
    Forward.RowWord (item z j) (Forward.seed r.a) (Forward.route r.a) j
      (z.getByte (Stores.RingMeta.capAt j)).toNat (Forward.value r.a j) := by
  have seed := ownerSeed r f launch
  have bound : (z.getMem 4368).toNat < 2049 := by rw [seed]; exact (Forward.seed_small _).trans (by decide)
  rw [← seed,← r.routeWord f launch,← r.rowDigit f launch j (by omega)]
  refine ⟨?_,?_,ringDirection z j,?_,?_⟩
  · rw [item,(read_pair _ _ _ _ _ _).1,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,ownIndex,Forward.own_nat bound]
    exact Nat.mod_eq_of_lt ((Forward.column_lt bound _ _).trans (by decide : 2049 < 2^16))
  · rw [item,(read_pair _ _ _ _ _ _).2,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,ownIndex,ringBits]
    change (Forward.reduce (Forward.next (Forward.ownIndex z j) (Forward.bits z j) ^^^ 1)).toNat % 2^16 = _
    rw [Forward.sibling_nat bound]
    exact Nat.mod_eq_of_lt ((Forward.sibling_lt _ _ _).trans (by decide : 2049 < 2^16))
  · rw [item,(read_digits _ _ _ _ _ _).1]
  · rw [item,(read_digits _ _ _ _ _ _).2]

end RowRead
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

namespace RowRead
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Accepted)
open Verifier.Unary (Node)
open Verifier.Descriptors (profileIndex)
variable {A : Accepted} {h : Hash} {sig : Wire.Sig2752 (profileIndex A)}

open RingRows (Frame Safe addr degree width w)
open RingRows.LogCharge (siblingTag guardTag)
open RingRows.Twin (initial serial guard_serial)
open Stores.RingMeta (Ordinary item slot)
open Uniform2754.Calls (cap)

structure Params (A : Accepted) (z : MachineState) : Prop where
  head : z.getMem 4096 = Unpack.tag A
  pad : z.getMem 4112 = 0
  rows : ∀ j, j ≤ 45 → Forward.RowWord (z.getMem (RingRows.addr j)) (Forward.seed A)
    (Forward.route A) j (if j = 45 then (extractByte (z.getMem (RingRows.addr j)) 5).toNat else cap j)
    (Forward.value A j)
  last : (z.getByte 5166).toNat = Forward.value A 46

variable {x : Paid} {d w' z s i a b u v d₀ w₀ z₀ : MachineState} {y j : ℕ}

theorem params (r : Retained x d₀ w₀ z₀ s i) (f : Front x d w' y u z a b)
    (launch : Launch x d w') (start : Ordinary z v) : Params r.a v := by
  refine ⟨start.head.trans (r.rowTag f).symm,start.pad,?_,?_⟩
  · intro j hj
    change Forward.RowWord (v.getMem (slot j)) _ _ _ (if j = 45 then
      (extractByte (v.getMem (slot j)) 5).toNat else cap j) _
    rw [start.saved j (by omega)]
    have read := metaWord r f launch j (by omega)
    by_cases top : j = 45
    · rw [if_pos top,read.degree]
      exact read
    · have small : cap j < 2^8 := by unfold cap; split_ifs <;> decide
      rw [f.ring.parameters.caps j (by omega),BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at read
      rw [if_neg top]
      exact read
  · change (extractByte (v.getMem 5160) 6).toNat = _
    rw [start.outside 5160 (by decide) (by decide) (.inl (by decide))]
    exact r.rowDigit f launch 46 (by decide)

theorem Params.move (p : Params A s) (f : Frame s v) : Params A v := by
  refine ⟨(f 4096 (by decide)).trans p.head,(f 4112 (by decide)).trans p.pad,?_,?_⟩
  · intro j hj
    have ok : Safe (RingRows.addr j) := by
      right; right; right; left
      simp only [RingRows.addr,w,BitVec.toNat_ofNat]
      omega
    rw [f _ ok]
    exact p.rows j hj
  · change (extractByte (v.getMem 5160) 6).toNat = _
    rw [f 5160 (by decide)]
    exact p.last

theorem Params.count (p : Params A s) (hj : j < 45) : degree s j = Forward.rowCap j := by
  have eq := (p.rows j hj.le).degree
  rw [if_neg hj.ne] at eq
  rw [degree,Forward.rowCap,if_neg hj.ne,if_neg hj.ne,eq]

theorem Params.small (p : Params A s) (hj : j ≤ 45) : degree s j < 64 := by
  rcases eq_or_lt_of_le hj with rfl|lt
  · change 35 < 64; decide
  · rw [p.count lt,Forward.rowCap,if_neg lt.ne]
    unfold cap
    split_ifs <;> decide

theorem Params.mate (p : Params A s) (hj : j ≤ 45) :
    siblingTag s j = w (initial (other A j) j + 256*Forward.value A j) := by
  rw [siblingTag,serial,(p.rows j hj).sib,(p.rows j hj).value]
  rfl

theorem Params.guard (p : Params A s) :
    guardTag s 45 = w (initial (active A 45) 45 + 256*(Forward.value A 46+13)) := by
  rw [guardTag,guard_serial,(p.rows 45 le_rfl).own,p.last]
  rfl

end RowRead
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

namespace RowRead
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Accepted)
open Verifier.Unary (Node)
open Verifier.Descriptors (profileIndex)
variable {A : Accepted} {h : Hash} {sig : Wire.Sig2752 (profileIndex A)}

open RingRows (Frame Safe addr degree width w)
open RingRows.LogCharge (siblingTag guardTag Tags)
open RingRows.Twin (initial atWord cell labelAt closeAt closePlain Computed
  target capRad RowWay PrefixCells RowInput DescentLog parentAt labelPair)
variable {s t u v : MachineState} {d j k : ℕ}

structure LayerAt (h : Hash) (A : Accepted) (j : ℕ) (s t : MachineState) : Prop where
  pair : j < 45 → parentAt h (Unpack.tag A) j (active A j) (Forward.rowCap j)
    (labelPair s j (active A j)) = labelAt t j (active A j)
  sibling : Unary.ordinary h (Unpack.tag A) (w (initial (other A j) j)) (Forward.value A j)
    (atWord t (cell (j+1))) = labelAt t j (other A j)
  guard : j = 45 →
    closeAt h (Unpack.tag A) (w (initial (active A j) j))
      (if Forward.value A 46 = 22 then 135 else 131) (Forward.value A 46+13)
      (atWord t (cell 0)) = labelAt t j (active A j)
  upper : ∀ m, j < m → m ≤ 45 → atWord t (cell (m+1)) = atWord s (cell (m+1))
  first : j < 45 → atWord t (cell 0) = atWord s (cell 0)

theorem atWord_move (same : t.mem = s.mem) (q : BitVec 64) : atWord t q = atWord s q := by
  unfold atWord MachineState.getMem
  rw [same]

theorem label_move (same : t.mem = s.mem) (j : ℕ) : labelAt t j = labelAt s j := by
  funext i
  exact atWord_move same _

theorem endLayer (p : Params A s) (hj : j ≤ 45) (before : u.mem = s.mem)
    (tags : Tags j s u) (after : t.mem = v.mem)
    (line : PrefixCells h (Forward.depth A) j (degree s j)
      (width (Forward.depth A) j) u v) : LayerAt h A j s t := by
  have head : u.getMem 4096 = Unpack.tag A := (congrFun before 4096).trans p.head
  obtain ⟨l,r⟩ := Forward.in_row (Forward.seed_lt A) (Forward.route A) j
  have own := line.data (active A j) l
  have alt := line.data (other A j) r
  have z (lt : j < 45) : u.getReg .x31 = 0 := tags.guard.trans (if_neg lt.ne)
  constructor
  · intro lt
    have eq := own.parent (z lt)
    rw [head,p.count lt,labelPair,label_move before] at eq
    rw [labelPair,label_move after]
    exact eq
  · have lim : Forward.value A j ≤ degree s j := by
      have small : Forward.value A j ≤ Forward.rowCap j :=
        Forward.digit_le (Alphabet.decode (Verifier.RingDigits.rankOf A)) j (by omega)
      rcases eq_or_lt_of_le hj with e|lt
      · subst j
        exact small.trans (by decide : 13 ≤ 35)
      · rw [p.count lt]
        exact small
    have rad : capRad u (degree s j) (Forward.value A j) = 131 := by
      rcases eq_or_lt_of_le hj with e|lt
      · subst j
        have small : Forward.value A 45 ≤ 13 := Forward.digit_le (Alphabet.decode (Verifier.RingDigits.rankOf A)) 45 (by decide)
        exact if_neg (fun bad => absurd (show Forward.value A 45 = 35 from bad.1) (by omega))
      · exact if_neg (fun bad => bad.2 (z lt))
    have eq := alt.read (j+1) (by omega) _ lim
      (.inl ⟨rfl,(tags.want.trans (p.mate hj)).symm⟩)
    rw [head,rad,closePlain] at eq
    rw [atWord_move after,label_move after]
    exact eq
  · intro e
    subst j
    have lim : Forward.value A 46 ≤ 22 :=
      (Forward.guard_digits (Alphabet.decode (Verifier.RingDigits.rankOf A))).2.2.1
    have rad : capRad u (degree s 45) (Forward.value A 46+13) =
        if Forward.value A 46 = 22 then 135 else 131 := by
      have nz := tags.seed rfl
      change (if Forward.value A 46+13 = 35 ∧ u.getReg .x31 ≠ 0 then _ else _) = _
      split_ifs <;> first | rfl | omega | contradiction
    have tag := (tags.guard.trans (if_pos rfl)).trans p.guard
    have eq := own.read 0 (by decide) (Forward.value A 46+13)
      (show Forward.value A 46+13 ≤ 35 by omega) (.inr ⟨rfl,tag.symm⟩)
    rw [head,rad] at eq
    rw [atWord_move after,label_move after]
    exact eq
  · intro m lo hi
    rw [atWord_move after,← atWord_move before]
    apply line.keep _ (by omega)
    intro c hc k hk pick
    rcases pick with ⟨e,_⟩|⟨e,_⟩ <;> omega
  · intro lt
    rw [atWord_move after,← atWord_move before]
    apply line.keep _ (by decide)
    intro c hc k hk pick
    rcases pick with ⟨e,_⟩|⟨_,e⟩
    · omega
    rw [z lt] at e
    have := RingRows.width_max (Forward.depth A) j
    have := p.small hj
    have nat := congrArg BitVec.toNat e
    simp only [w,initial,BitVec.toNat_ofNat,BitVec.toNat_zero] at nat
    omega

end RowRead
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
