import SignLogRingReadRoute2752
import SignLogRingReadBits2752
import SignLogRetainedFields2752
import SignLogRingReadLayer2752
import SignLogRingReadStart2752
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

/-- After completing the active column, the opposite mark suffices to
identify both children. No condition on either shallow mark is needed. -/
def Cut (h : Hash) (A : Accepted) (sig : Wire.Sig2752 (profileIndex A))
    (j : ℕ) (v : ℕ → Node) : Prop :=
  RingWalk.labels A sig h =
    RingWalk.descend h A (RingWalk.fields A sig) j (v (active A j))

def Mate (h : Hash) (A : Accepted) (sig : Wire.Sig2752 (profileIndex A))
    (j : ℕ) (v : ℕ → Node) : Prop :=
  let D := RingWalk.fields A sig
  Unary.ordinary h D.header (RingWalk.otherBase A j) (Forward.value A j) (D.mark j) =
    v (other A j)

variable {j : ℕ} {v u : ℕ → Node}

theorem Mate.ordered (mate : Mate h A sig j v) :
    RingWalk.ordered h A (RingWalk.fields A sig) j (v (active A j)) = children A j v := by
  dsimp only [Mate] at mate
  rw [RingWalk.ordered,childOrder]
  dsimp only
  rw [mate]

theorem top (guard : Unpack.guardResult A sig.guard.val h = v (active A 45)) :
    Cut h A sig 45 v := by
  unfold Cut RingWalk.labels
  rw [guard]

theorem Cut.step (cut : Cut h A sig (j+1) v) (mate : Mate h A sig (j+1) v)
    (parent : RingWalk.parent h A (RingWalk.fields A sig) j (children A (j+1) v) =
      u (active A j)) : Cut h A sig j u := by
  unfold Cut at cut ⊢
  rw [cut,RingWalk.descend,mate.ordered,parent]

def Before (h : Hash) (A : Accepted) (sig : Wire.Sig2752 (profileIndex A))
    (j : ℕ) (v : ℕ → Node) : Prop :=
  j < 45 → RingWalk.labels A sig h = RingWalk.descend h A (RingWalk.fields A sig) j
    (RingWalk.parent h A (RingWalk.fields A sig) j (children A (j+1) v))

theorem Cut.before (cut : Cut h A sig (j+1) v) (mate : Mate h A sig (j+1) v) :
    Before h A sig j v := by
  intro _
  unfold Cut at cut
  rw [cut,RingWalk.descend,mate.ordered]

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

variable {x : Paid} {d w z s i a b u t : MachineState} {y : ℕ}

def Recorded (x : Paid) (a : MachineState) : Prop :=
  ∃ d w y u z b, Front x d w y u z a b ∧ Launch x d w ∧
    ∀ {d₀ w₀ z₀ s i : MachineState} (r : Retained x d₀ w₀ z₀ s i), KeptCopy a s →
    ∃ L, Before x.h r.a r.wire 1 L ∧
      ∀ m, m < 8 * 2^Forward.depth r.a → ordinaryNode a (Row2.dst .labels m) = L m

theorem Recorded.rows (saved : Recorded x a) : OrdinaryRows x a := by
  constructor
  intro d₀ w₀ z₀ s i b₀ u₀ d₁ w₁ z₁ y₀ r _ copy
  obtain ⟨d,w,y,u,z,b,f,launch,rows⟩ := saved
  obtain ⟨L,path,data⟩ := rows r copy
  refine ⟨?_,r.menuDegrees f launch,r.rowSeed,r.rowHeader f,r.menuTurns f launch copy⟩
  dsimp only
  rw [r.rowSeed,copied (A := r.a) (v := L) data]
  exact path (by decide)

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

open Signer.PackValue (addr triple)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

theorem unpack (lo mid hi : Word) :
    Unpack.node (hi ++ (mid ++ lo)).toNat = ⟨lo,mid,hi⟩ := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (mid ++ lo).isLt,
    BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt lo.isLt,
    Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  have a := lo.isLt
  have b := mid.isLt
  have c := hi.isLt
  unfold Unpack.node
  congr 1 <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat] <;> omega

theorem fromWords (a : MachineState) (j : ℕ) :
    Unpack.node (triple a.mem j).toNat = ordinaryNode a (Signer.PackValue.addr j) :=
  unpack _ _ _

variable {x : Paid} {d w z s i a : MachineState}

theorem unchanged (r : Retained x d w z s i) (copy : KeptCopy a s)
    (j : ℕ) (range : j = 1 ∨ 4 ≤ j ∧ j < 48) :
    r.fieldAt j = (triple a.mem j).toNat := by
  have e : ¬ (48 ≤ j ∧ j < 69) := by omega
  rw [Retained.fieldAt,OwnerFinish.input,OwnerFinish.expected,dif_neg e,
    OwnerCodec.replacement,if_neg (show j ≠ 2 by omega),if_neg (show j ≠ 3 by omega),
    if_neg (show j ≠ 138 by omega),if_neg e,copy.inputs.triple _ (by omega)]
  rfl

theorem guard (r : Retained x d w z s i) (copy : KeptCopy a s) :
    Unpack.node r.wire.guard.val = ordinaryNode a 0x70018 := by
  change Unpack.node (r.fieldAt 1) = _
  rw [unchanged r copy 1 (.inl rfl),fromWords]
  rfl

theorem mark (r : Retained x d w z s i) (copy : KeptCopy a s)
    (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ 45) :
    (RingWalk.fields r.a r.wire).mark j = ordinaryNode a (Row2.dst .siblings (j-2)) := by
  have p : Signer.PackValue.addr (2+j) = Row2.dst .siblings (j-2) := by
    rw [Signer.PackValue.addr,Row2.dst,Row2.word]
    congr 1
    omega
  simp only [RingWalk.fields,dif_pos (show j < 131 by omega),r.markField]
  rw [unchanged r copy _ (.inr (by omega)),fromWords,p]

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

structure Surface (A : Accepted) (sig : Wire.Sig2752 (profileIndex A)) (j : ℕ)
    (s : MachineState) : Prop where
  guard : j < 45 → Unpack.node sig.guard.val = atWord s (cell 0)
  marks : ∀ m, j < m → m ≤ 45 → (RingWalk.fields A sig).mark m = atWord s (cell (m+1))

theorem stamp (j i n : ℕ) :
    Forward.address j i n = initial i j + 256*n := by
  unfold Forward.address initial
  omega

theorem activeBase (A : Accepted) (j : ℕ) :
    RingWalk.ownBase A j = w (initial (active A j) j) := by
  rw [RingWalk.ownBase,stamp]
  rfl

theorem peerBase (A : Accepted) (j : ℕ) :
    RingWalk.otherBase A j = w (initial (other A j) j) := by
  rw [RingWalk.otherBase,stamp]
  rfl

theorem LayerAt.parent (row : LayerAt h A j s t) (sig : Wire.Sig2752 (profileIndex A))
    (lo : 2 ≤ j) (lt : j < 45) :
    RingWalk.parent h A (RingWalk.fields A sig) j (children A (j+1) (labelAt s (j+1))) =
      labelAt t j (active A j) := by
  have serial : RingWalk.serial A (RingWalk.fields A sig) j =
      w (initial (active A j) j + 256*Forward.rowCap j) := by
    simp only [RingWalk.serial,if_neg (show j ≠ 1 by omega),activeBase,Unary.tag]
    exact RingRows.w_add _ _
  rw [RingWalk.parent,RingWalk.request,serial,activeBase]
  exact row.pair lt

theorem guardResult (A : Accepted) (h : Hash) (sig : Wire.Sig2752 (profileIndex A)) :
    Unpack.guardResult A sig.guard.val h =
      closeAt h (Unpack.tag A) (w (initial (active A 45) 45))
        (if Forward.value A 46 = 22 then 135 else 131) (Forward.value A 46+13)
        (Unpack.node sig.guard.val) := by
  have lane (n : ℕ) : Unpack.lane A n = Unary.tag (w (initial (active A 45) 45)) n := by
    rw [Unpack.lane,stamp]
    exact (RingRows.w_add _ _).symm
  have base : Unpack.lane A 0 = w (initial (active A 45) 45) := activeBase A 45
  rw [Unpack.guardResult,Unpack.initialQuery,base,lane (Forward.value A 46+12)]
  rfl

theorem LayerAt.surface (row : LayerAt h A (j+1) s t) (p : Surface A sig j t) :
    Surface A sig (j+1) s := by
  constructor
  · intro lt
    exact (p.guard (by omega)).trans (row.first lt)
  · intro m lo hi
    exact (p.marks m (by omega) hi).trans (row.upper m lo hi)

theorem LayerAt.advance (row : LayerAt h A (j+1) s t) (lo : 1 ≤ j) (hi : j+1 ≤ 45)
    (p : Surface A sig j t) (beginAt : Before h A sig (j+1) (labelAt s (j+2))) :
    Before h A sig j (labelAt t (j+1)) := by
  have mate : Mate h A sig (j+1) (labelAt t (j+1)) := by
    dsimp only [Mate]
    rw [p.marks _ (by omega) hi,peerBase]
    exact row.sibling
  have cut : Cut h A sig (j+1) (labelAt t (j+1)) := by
    rcases eq_or_lt_of_le hi with e|lt
    · have eq : j = 44 := by omega
      subst j
      apply top
      rw [guardResult,p.guard (by decide)]
      exact row.guard rfl
    · unfold Cut
      rw [beginAt lt,row.parent sig (by omega) lt]
  exact cut.before mate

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

theorem layer (row : RowWay h (Forward.depth A) j s t)
    (input : RowInput (Forward.depth A) j s) (p : Params A s) (hi : j ≤ 45) :
    LayerAt h A j s t ∧ RowInput (Forward.depth A) (j-1) t := by
  obtain ⟨u,v,first,tags,last,run,bounds⟩ := row.turn
  have pad : u.getMem 4112 = 0 := (congrFun first 4112).trans p.pad
  have cells := run.cells (RingRows.width_max _ _) hi (p.small hi) pad (input.setup tags)
  exact ⟨endLayer p hi first tags last cells,
    input.ok.move row.frame,input.last.move row.frame,fun _ => (bounds input).radix⟩

/-- Pull the saved marks back to where the signer writes them. Carry
the descent equation forward over the same sequence of rows. -/
theorem run (path : DescentLog h (Forward.depth A) k s t) (hi : k ≤ 44)
    (p : Params A s) (input : RowInput (Forward.depth A) (k+1) s)
    (final : Surface A sig 1 t) :
    Surface A sig (k+1) s ∧
    (Before h A sig (k+1) (labelAt s (k+2)) → Before h A sig 1 (labelAt t 2)) := by
  induction path with
  | done => exact ⟨final,fun r => r⟩
  | @step k s u t row rest ih =>
    obtain ⟨data,next⟩ := layer row input p (by omega)
    obtain ⟨mid,carry⟩ := ih (by omega) (p.move row.frame) next final
    exact ⟨data.surface mid,fun reach => carry (data.advance (by omega) (by omega) mid reach)⟩

theorem replay (path : DescentLog h (Forward.depth A) 44 s t)
    (p : Params A s) (input : RowInput (Forward.depth A) 45 s) (final : Surface A sig 1 t) :
    Before h A sig 1 (labelAt t 2) :=
  (run path le_rfl p input final).2 (fun lt => (Nat.lt_irrefl 45 lt).elim)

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

open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open RingRows.Twin (cellSlot slot_source label_source loc)
open Attached.Route (height)

theorem copyWords {p q : Word}
    (eq : ∀ k, Row2.Lane k → t.getMem (p+k) = s.getMem (q+k)) :
    ordinaryNode t p = atWord s q := by
  have low := eq 0 (.inl rfl)
  rw [BitVec.add_zero,BitVec.add_zero] at low
  unfold ordinaryNode Signer.MenuChain.load atWord
  rw [low,eq 8 (.inr (.inl rfl)),eq 16 (.inr (.inr rfl))]

variable {x : Paid} {d₀ w₀ z₀ i a b : MachineState}

theorem surface (r : Retained x d₀ w₀ z₀ s i) (out : Row2.Output t u d)
    (kept : KeptCopy u a) (copy : KeptCopy a s) : Surface r.a r.wire 1 t := by
  have allCopy : KeptCopy u s :=
    ⟨kept.inputs.trans copy.inputs,fun q lo hi => (copy.labels q lo hi).trans (kept.labels q lo hi)⟩
  constructor
  · intro _
    rw [guard r allCopy]
    exact copyWords out.field
  · intro m lo hi
    rw [mark r allCopy m (by omega) hi,cellSlot]
    have data := copyWords (out.sibling (m-2) (by omega))
    rw [slot_source,show m-2+2 = m by omega] at data
    exact data

theorem copiedLabel (out : Row2.Output t u d) (last : RingRows.Start d 1 t)
    (kept : KeptCopy u a) (m : ℕ) (hi : m < 8*2^d) :
    ordinaryNode a (Row2.dst .labels m) = labelAt t 2 m := by
  have size := Nat.pow_le_pow_right (n := 2) (by decide) last.hi
  apply copyWords
  intro k lane
  have bound := lane.bounds.1
  have room : 0x44000 ≤ (Row2.dst .labels m+k).toNat ∧
      (Row2.dst .labels m+k).toNat < 0x48000 := by
    rw [Row2.dst,Row2.word,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  rw [kept.labels _ room.1 room.2,out.label m hi k lane,label_source last]
  rfl

variable {d' w' z : MachineState} {y : ℕ}

theorem fromLog (f : Front x d' w' y u z a b) (launch : Launch x d' w')
    (log : StoredLog x.h x.p z a) : Recorded x a := by
  refine ⟨d',w',y,u,z,b,f,launch,?_⟩
  intro d₀ w₀ z₀ s i r copy
  obtain ⟨v,⟨m,t,meta,input,path,last,out⟩,kept⟩ := log
  have eq := depth_eq r
  rw [← eq] at path input last out
  exact ⟨labelAt t 2,replay path (params r f launch meta) input
    (surface r out kept copy),copiedLabel out last kept⟩

end RowRead
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
