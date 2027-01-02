import SignLogRetainedTables2752
import LowerLeafBankProof

/-! See SignLogRetainedMarks2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Attached (Layer)
open LowerLeaf (chains rounds slot markAddr slot_lt mark_nat buf_range earlierMark
  AtMark Turn ViaMarks Body Chain Via SmallAcc)
open LeafMark (live endpointAddr)
open PairWrite (Node Ends)
variable {l : Layer} {d k j n : ℕ} {s t u v : MachineState} {h : Hash}
  {F : ℕ → Node → Node} {P : MachineState → Prop} {X Z : Node}

def SuffixRun (F : ℕ → Node → Node) : ℕ → ℕ → Node → Node → Prop
  | _, 0, x, z => x = z
  | k, n+1, x, z => SuffixRun F (k+1) n (F k x) z

def MarkLaw (l : Layer) (h : Hash) (d : ℕ) (P : MachineState → Prop)
    (F : ℕ → Node → Node) : Prop :=
  ∀ k s t X, AtMark l s 0 d k → k < rounds l → Turn l h 0 d k s t →
    P s → live s X → P t ∧ live t (F k X)

def MarkRead (l : Layer) (s : MachineState) (j : ℕ) (X : Node) : Prop :=
  FoldRound.Represents (s.getMem (markAddr l j)) (s.getMem (markAddr l j + 8))
    (s.getMem (markAddr l j + 16)) X

theorem MarkRead.move (a : MarkRead l s j X)
    (keep : ∀ p : Word, p.toNat ≤ 16 →
      t.getMem (markAddr l j + p) = s.getMem (markAddr l j + p)) :
    MarkRead l t j X := by
  have zero := keep 0 (by decide)
  rw [BitVec.add_zero] at zero
  unfold MarkRead
  rw [zero,keep 8 (by decide),keep 16 (by decide)]
  exact a

theorem MarkRead.save (a : live s X)
    (lo : t.getMem (markAddr l j) = s.getReg .x13)
    (mid : t.getMem (markAddr l j + 8) = s.getReg .x14)
    (hi : t.getMem (markAddr l j + 16) = s.getReg .x15) :
    MarkRead l t j X := by
  unfold MarkRead
  rw [lo,mid,hi]
  exact a

theorem initialLive (a : SmallAcc s) : ∃ X, live s X := by
  let y := LeafPoly.value (LeafPoly.acc s)
  have hy : y < 2^129 := lt_trans a (by decide : 2^121 * 131 < 2^129)
  refine ⟨BitVec.ofNat 129 y,?_,?_⟩
  · unfold y LeafPoly.value LeafPoly.acc at hy
    omega
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hy]
    unfold y LeafPoly.value LeafPoly.acc
    omega

theorem MarkLaw.suffix (law : MarkLaw l h d P F) (hd : d < chains l)
    (q : ViaMarks l h 0 d k s t) (p : P s) (a : live s X) :
    ∃ Z, live t Z ∧ SuffixRun F k (rounds l-k) X Z ∧
      ∀ j, k ≤ j → j < rounds l → ∃ U,
        MarkRead l t (slot l d j) U ∧ SuffixRun F j (rounds l-j) U Z := by
  induction q generalizing X with
  | endAt =>
    refine ⟨X,a,?_,fun _ lo hi => (Nat.not_lt.mpr lo hi).elim⟩
    rw [Nat.sub_self,SuffixRun]
  | @next k s v t e hk turn rest ih =>
    obtain ⟨p',a'⟩ := law k s v X e hk turn p a
    obtain ⟨Z,last,run,marks⟩ := ih p' a'
    have full : SuffixRun F k (rounds l-k) X Z := by
      rw [show rounds l-k = rounds l-(k+1)+1 by omega,SuffixRun]
      exact run
    refine ⟨Z,last,full,?_⟩
    intro j lo hi
    by_cases eq : j = k
    · subst j
      obtain ⟨x,y,z⟩ := turn.saved rfl
      refine ⟨X,?_,full⟩
      apply (MarkRead.save a x y z).move
      intro off bound
      exact rest.frame _ (earlierMark l (slot_lt hd hk.le) (by unfold slot; omega) off bound)
    · exact marks j (by omega) hi

#print axioms SuffixRun
#print axioms MarkLaw
#print axioms MarkRead

#print axioms MarkRead.move
#print axioms MarkRead.save
#print axioms initialLive
#print axioms MarkLaw.suffix
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
