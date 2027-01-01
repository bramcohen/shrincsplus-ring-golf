import ReaderInstalledEquations2752

/-! See docs/reduction/ReaderInstalledProducer2752.md §24. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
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

open RingRows (degree width w)
open RingRows.Twin (initial seedNode cutNode closeAt closePlain pairQuery)

open RingRows.LogCharge (Tags)
open RingRows.Twin (atWord labelAt labelPair cell capRad firstNode target ForwardData
  ForwardRowWay RowInput)
variable {V : Nodes} {lo hi : BitVec 64} {j i : ℕ} {s t u : MachineState}

def BufferAt (A : Accepted) (V : Nodes) (j : ℕ) (s : MachineState) : Prop :=
  ∀ i, i < width (Forward.depth A) j → labelAt s j i = V j i 0

structure Landing (A : Accepted) (V : Nodes) (j : ℕ) (t : MachineState) : Prop where
  buffer : BufferAt A V j t
  mate : atWord t (cell (j+1)) = V j (other A j) (Forward.value A j)
  guard : j = 45 → atWord t (cell 0) = V 45 (active A 45) (Forward.value A 46+13)

theorem Equations.launchNode (eq : Equations h A lo hi V) (low : 2 ≤ j) (high : j ≤ 45)
    (p : Params A s) (left : s.getMem 16 = lo) (right : s.getMem 24 = hi)
    (prev : j < 45 → BufferAt A V (j+1) s) (before : u.mem = s.mem)
    (tags : Tags j s u) (inside : i < width (Forward.depth A) j) :
    firstNode h u j i (chainLen j) = V j i (chainLen j) := by
  have head : u.getMem 4096 = Unpack.tag A := (congrFun before 4096).trans p.head
  unfold firstNode
  rw [head]
  rcases eq_or_lt_of_le high with e|lt
  · subst j
    have l : u.getMem 16 = lo := (congrFun before 16).trans left
    have r : u.getMem 24 = hi := (congrFun before 24).trans right
    rw [if_neg (tags.seed rfl),l,r]
    exact (eq.seed i inside).symm
  · have zero := tags.guard.trans (if_neg lt.ne)
    have same : labelPair u j i = childrenAt V j i := by
      unfold labelPair childrenAt
      rw [label_move before,prev lt _ (childInside (b := 0) inside (by decide)),
        prev lt _ (childInside (b := 1) inside (by decide))]
    rw [if_pos zero,same]
    exact (eq.pair j low lt i inside).symm

theorem Equations.layer (eq : Equations h A lo hi V) (low : 2 ≤ j) (high : j ≤ 45)
    (row : ForwardRowWay h (Forward.depth A) j s t)
    (input : RowInput (Forward.depth A) j s) (p : Params A s)
    (left : s.getMem 16 = lo) (right : s.getMem 24 = hi)
    (prev : j < 45 → BufferAt A V (j+1) s) :
    Landing A V j t ∧ LayerAt h A j s t ∧ RowInput (Forward.depth A) (j-1) t := by
  obtain ⟨u,v,first,tags,last,run,bounds⟩ := row.turn
  have pad : u.getMem 4112 = 0 := (congrFun first 4112).trans p.pad
  have head : u.getMem 4096 = Unpack.tag A := (congrFun first 4096).trans p.head
  obtain ⟨cells,data⟩ := run.cells (RingRows.width_max _ _) high (p.small high) pad
    (input.setup tags)
  refine ⟨?_,endLayer p high first tags last cells,
    input.ok.move row.frame,input.last.move row.frame,fun _ => (bounds input).radix⟩
  have count : degree s j = chainLen j := by
    rcases eq_or_lt_of_le high with e|lt
    · subst j; rfl
    · rw [p.count lt,chainLen,if_neg lt.ne]
  rw [count] at data
  have rad : capRad u (chainLen j) (chainLen j) = inputRad j (chainLen j) := by
    rcases eq_or_lt_of_le high with e|lt
    · subst j
      rw [capRad,if_pos ⟨rfl,tags.seed rfl⟩]
      <;> rfl
    · simp [capRad,inputRad,lt.ne,tags.guard]
  have mark (i : ℕ) (inside : i < width (Forward.depth A) j)
      (m : ℕ) (hm : m ≤ 46) (k : ℕ) (hk : k ≤ chainLen j)
      (hit : target u j m (w (initial i j+256*k))) : atWord t (cell m) = V j i k := by
    have e := (data i inside).marked m hm k hk hit
    rw [head,rad,eq.launchNode low high p left right prev first tags inside] at e
    exact (atWord_move last _).trans (e.trans (eq.cut low high inside le_rfl hk))
  obtain ⟨l,r⟩ := Forward.in_row (Forward.seed_lt A) (Forward.route A) j
  constructor
  · intro i inside
    have e := (data i inside).finalNode
    rw [head,rad,eq.launchNode low high p left right prev first tags inside,← cutZero] at e
    rw [label_move last]
    exact e.trans (eq.cut low high inside le_rfl (Nat.zero_le _))
  · have lim : Forward.value A j ≤ chainLen j := by
      have small : Forward.value A j ≤ Forward.rowCap j :=
        Forward.digit_le (Alphabet.decode (Verifier.RingDigits.rankOf A)) j (by omega)
      rcases eq_or_lt_of_le high with e|lt
      · subst j
        exact small.trans (by decide : 13 ≤ 35)
      · rw [chainLen,if_neg lt.ne]
        exact small
    exact mark _ r (j+1) (by omega) _ lim (.inl ⟨rfl,(tags.want.trans (p.mate high)).symm⟩)
  · intro e
    subst j
    have lim : Forward.value A 46 ≤ 22 :=
      (Forward.guard_digits (Alphabet.decode (Verifier.RingDigits.rankOf A))).2.2.1
    have tag := (tags.guard.trans (if_pos rfl)).trans p.guard
    exact mark _ l 0 (by decide) (Forward.value A 46+13) (show Forward.value A 46+13 ≤ 35 by omega)
      (.inr ⟨rfl,tag.symm⟩)

#print axioms Equations.launchNode
#print axioms Equations.layer
end RowRead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
