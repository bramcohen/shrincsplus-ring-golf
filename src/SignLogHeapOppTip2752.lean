import SignLogHeapLinks2752
import SignLogHeapResumeSeek2752
import SignLogReturnReports2752

/-!
The selected trail and its opposite tip read the same words from two root hits of one heap
(`SignLogHeapChildSlotUse2752.md` §4, `View`, `wordsGoal`, `oppGoal`).

* `View t v`: `v` keeps the two operand registers of `t` and every `High` word.
* `halves_eq`: a doubleword is fixed by its two 32-bit halves.
* `words_eq`: two realizations of one heap agree on words `+0`, `+8`, `+16` of every slot; so do
  two views of them.
* `trail_view`: the explicit trail of `t` (`pairsOf`) is a trail of any view of `t`, and of any
  realization of the same heap with the same operand registers.
* `opp`: for root hits `t`, `u` of one heap with `Links` and views `v`, `w`, every place `p` has
  one `a` with `Trail p l a v`, `Trail p l a w`, `SameCells l p v w a` and equal opposite-tip
  labels.

The hypotheses are jointly satisfiable: `t = u = v = w` at a root hit of a heap with `Links`
(`links_zero` and the searches of `SignLogHeapSearchDet2752`).
-/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Trail)
open LowerFrames (choose w count addr base)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {l : Layer} {I J : Inputs} {H : Heap} {t u v x : MachineState}

/-- `v` keeps the operand registers of `t` and every `High` word. -/
def View (t v : MachineState) : Prop :=
  v.getReg .x17 = t.getReg .x17 ∧ v.getReg .x18 = t.getReg .x18 ∧
    ∀ a, High a → v.getMem a = t.getMem a

theorem halves_split (x : Word) :
    x.toNat = (extractWord32 x 0).toNat + 2^32 * (extractWord32 x 1).toNat := by
  have hx : x.toNat < 2^64 := x.isLt
  simp only [extractWord32,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.zero_mul,Nat.one_mul,pow_zero,Nat.div_one]
  omega

theorem halves_eq {a b : Word} (h0 : extractWord32 a 0 = extractWord32 b 0)
    (h1 : extractWord32 a 1 = extractWord32 b 1) : a = b := by
  apply BitVec.eq_of_toNat_eq
  rw [halves_split a,halves_split b,h0,h1]

theorem slot_high {j : ℕ} {a : Word} (r : Realizes l I H t) (s : Slot l H j a) {off : ℕ}
    (ho : off < 32) : High (a + w off) := by
  obtain ⟨j2,jc,k,hk,rfl⟩ := s
  have kc := lt_of_lt_of_le hk (r.room j j2 jc)
  exact rec_high jc kc.le ho kc

theorem words_eq (r₁ : Realizes l I H t) (r₂ : Realizes l J H u) {j : ℕ} {a : Word}
    (s : Slot l H j a) :
    t.getMem a = u.getMem a ∧ t.getMem (a + 8) = u.getMem (a + 8) ∧
      t.getMem (a + 16) = u.getMem (a + 16) := by
  have e := s.entry r₁
  obtain ⟨j2,jc,k,hk,rfl⟩ := s
  have A := r₁.recs j j2 jc k hk
  have B := r₂.recs j j2 jc k hk
  refine ⟨A.lo.trans B.lo.symm,A.hi.trans B.hi.symm,?_⟩
  have al := e.2.2
  have fit := e.2.1
  have n16 : (recAddr l j k + 16).toNat = (recAddr l j k).toNat + 16 := by
    rw [BitVec.toNat_add,show (16 : Word).toNat = 16 from rfl]; omega
  have n20 : (recAddr l j k + 20).toNat = (recAddr l j k).toNat + 20 := by
    rw [BitVec.toNat_add,show (20 : Word).toNat = 20 from rfl]; omega
  have a16 : alignToDword (recAddr l j k + 16) = recAddr l j k + 16 := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat,n16]; omega
  have a20 : alignToDword (recAddr l j k + 20) = recAddr l j k + 16 := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat,n20,n16]; omega
  have b16 : byteOffset (recAddr l j k + 16) / 4 = 0 := by rw [byteOffset_eq,n16]; omega
  have b20 : byteOffset (recAddr l j k + 20) / 4 = 1 := by rw [byteOffset_eq,n20]; omega
  have L1 := A.left
  have L2 := B.left
  have R1 := A.right
  have R2 := B.right
  rw [WordMem.getWord32_eq,a16,b16] at L1 L2
  rw [WordMem.getWord32_eq,a20,b20] at R1 R2
  exact halves_eq (L1.trans L2.symm) (R1.trans R2.symm)

theorem view_words (r₁ : Realizes l I H t) (vt : View t v) {j : ℕ} {a : Word}
    (s : Slot l H j a) :
    v.getMem a = t.getMem a ∧ v.getMem (a + 8) = t.getMem (a + 8) ∧
      v.getMem (a + 16) = t.getMem (a + 16) := by
  have h0 := slot_high r₁ s (off := 0) (by decide)
  have h8 := slot_high r₁ s (off := 8) (by decide)
  have h16 := slot_high r₁ s (off := 16) (by decide)
  have z : a + w 0 = a := by simp [w]
  rw [z] at h0
  exact ⟨vt.2.2 _ h0,vt.2.2 _ h8,vt.2.2 _ h16⟩

/-- Every member of the pairs at a level `≤ depth` is a slot; so is every chosen one. -/
theorem chosen_slot (r : RootHit l I H t) (lk : Links l H) (p : Place) {j : ℕ}
    (hj : j ≤ Signer.Scan.Attached.Route.depth p l) :
    ∃ i, Slot l H i (Signer.Scan.Lower.chosen (Signer.Scan.Attached.lower l)
      (Signer.Scan.Attached.Route.row p l) j (pairsOf l p t)) := by
  obtain ⟨a,b⟩ := pairs_slots r lk p hj
  unfold Signer.Scan.Lower.chosen
  split_ifs
  · exact a
  · exact b

theorem sibling_slot (r : RootHit l I H t) (lk : Links l H) (p : Place) {j : ℕ}
    (hj : j ≤ Signer.Scan.Attached.Route.depth p l) :
    ∃ i, Slot l H i (Signer.Scan.Lower.sibling (Signer.Scan.Attached.lower l)
      (Signer.Scan.Attached.Route.row p l) j (pairsOf l p t)) := by
  obtain ⟨a,b⟩ := pairs_slots r lk p hj
  unfold Signer.Scan.Lower.sibling
  split_ifs
  · exact b
  · exact a

/-- The trail of `t` moves to any state with the same operand registers and the same words at
`+16` of the chosen slots. -/
theorem children_move {c : Word} (e : x.getMem (c + 16) = t.getMem (c + 16)) :
    Signer.Scan.Lower.children x c = Signer.Scan.Lower.children t c := by
  show ((extractWord32 (x.getMem (c+16)) 0).zeroExtend 64,
      (extractWord32 (x.getMem (c+16)) 1).zeroExtend 64) =
    ((extractWord32 (t.getMem (c+16)) 0).zeroExtend 64,
      (extractWord32 (t.getMem (c+16)) 1).zeroExtend 64)
  rw [e]

/-- The trail of `t` moves to any state with the same operand registers and the same words at
`+16` of the chosen slots. -/
theorem trail_move {p : Place} {pairs : Signer.Scan.Lower.Pairs} (tr : Trail p l pairs t)
    (e17 : x.getReg .x17 = t.getReg .x17) (e18 : x.getReg .x18 = t.getReg .x18)
    (link : ∀ j, j < Signer.Scan.Attached.Route.depth p l →
      x.getMem (Signer.Scan.Lower.chosen (Signer.Scan.Attached.lower l)
        (Signer.Scan.Attached.Route.row p l) (j+1) pairs + 16) =
      t.getMem (Signer.Scan.Lower.chosen (Signer.Scan.Attached.lower l)
        (Signer.Scan.Attached.Route.row p l) (j+1) pairs + 16)) :
    Trail p l pairs x := by
  obtain ⟨tl,tr',⟨tc,ts,tn⟩,tz⟩ := tr
  exact ⟨e17.trans tl,e18.trans tr',⟨tc,ts,fun j hj => (children_move (link j hj)).trans (tn j hj)⟩,tz⟩

theorem opp_with_chosen (r₁ : RootHit l I H t) (r₂ : RootHit l J H u) (lk : Links l H)
    (vt : View t v) (wu : View u x) (p : Place) :
    ∃ a, Trail p l a v ∧ Trail p l a x ∧
      SignerLog.Scan.TargetStages.Retry.SameCells l p v x a ∧
      let ptr := Signer.Scan.Lower.chosen (Signer.Scan.Attached.lower l)
        (Signer.Scan.Attached.Route.row p l) 0 a
      v.getMem ptr = x.getMem ptr ∧ v.getMem (ptr + 8) = x.getMem (ptr + 8) := by
  have tr := trail_pairs p r₁ lk
  obtain ⟨e17,e18⟩ := Traverse.RootHit.same r₁ r₂
  have lv : ∀ j, j < Signer.Scan.Attached.Route.depth p l →
      v.getMem (Signer.Scan.Lower.chosen (Signer.Scan.Attached.lower l)
        (Signer.Scan.Attached.Route.row p l) (j+1) (pairsOf l p t) + 16) =
      t.getMem (Signer.Scan.Lower.chosen (Signer.Scan.Attached.lower l)
        (Signer.Scan.Attached.Route.row p l) (j+1) (pairsOf l p t) + 16) := by
    intro j hj
    obtain ⟨i,s⟩ := chosen_slot r₁ lk p (j := j+1) (by omega)
    exact (view_words r₁.real vt s).2.2
  have lu : ∀ j, j < Signer.Scan.Attached.Route.depth p l →
      u.getMem (Signer.Scan.Lower.chosen (Signer.Scan.Attached.lower l)
        (Signer.Scan.Attached.Route.row p l) (j+1) (pairsOf l p t) + 16) =
      t.getMem (Signer.Scan.Lower.chosen (Signer.Scan.Attached.lower l)
        (Signer.Scan.Attached.Route.row p l) (j+1) (pairsOf l p t) + 16) := by
    intro j hj
    obtain ⟨i,s⟩ := chosen_slot r₁ lk p (j := j+1) (by omega)
    exact (words_eq r₁.real r₂.real s).2.2.symm
  have lx : ∀ j, j < Signer.Scan.Attached.Route.depth p l →
      x.getMem (Signer.Scan.Lower.chosen (Signer.Scan.Attached.lower l)
        (Signer.Scan.Attached.Route.row p l) (j+1) (pairsOf l p t) + 16) =
      t.getMem (Signer.Scan.Lower.chosen (Signer.Scan.Attached.lower l)
        (Signer.Scan.Attached.Route.row p l) (j+1) (pairsOf l p t) + 16) := by
    intro j hj
    obtain ⟨i,s⟩ := chosen_slot r₁ lk p (j := j+1) (by omega)
    exact ((view_words r₂.real wu s).2.2).trans ((words_eq r₁.real r₂.real s).2.2.symm)
  have tv := trail_move tr vt.1 vt.2.1 lv
  have tx := trail_move tr (wu.1.trans e17.symm) (wu.2.1.trans e18.symm) lx
  obtain ⟨i0,s0⟩ := sibling_slot r₁ lk p (j := 0) (Nat.zero_le _)
  have wv := view_words r₁.real vt s0
  have wx := view_words r₂.real wu s0
  have wt := words_eq r₁.real r₂.real s0
  have lo : v.getMem (Signer.Scan.Lower.sibling (Signer.Scan.Attached.lower l)
      (Signer.Scan.Attached.Route.row p l) 0 (pairsOf l p t)) =
      x.getMem (Signer.Scan.Lower.sibling (Signer.Scan.Attached.lower l)
      (Signer.Scan.Attached.Route.row p l) 0 (pairsOf l p t)) :=
    wv.1.trans (wt.1.trans wx.1.symm)
  have hi : v.getMem (Signer.Scan.Lower.sibling (Signer.Scan.Attached.lower l)
      (Signer.Scan.Attached.Route.row p l) 0 (pairsOf l p t) + 8) =
      x.getMem (Signer.Scan.Lower.sibling (Signer.Scan.Attached.lower l)
      (Signer.Scan.Attached.Route.row p l) 0 (pairsOf l p t) + 8) :=
    wv.2.1.trans (wt.2.1.trans wx.2.1.symm)
  obtain ⟨ic,sc⟩ := chosen_slot r₁ lk p (j := 0) (Nat.zero_le _)
  have chosenV := view_words r₁.real vt sc
  have chosenX := view_words r₂.real wu sc
  have chosenW := words_eq r₁.real r₂.real sc
  refine ⟨pairsOf l p t,tv,tx,⟨?_,?_,?_,lo,hi⟩,?_⟩
  · exact vt.1.trans (e17.trans wu.1.symm)
  · exact vt.2.1.trans (e18.trans wu.2.1.symm)
  · intro j hj
    exact (lv j hj).trans (lx j hj).symm
  · exact ⟨chosenV.1.trans (chosenW.1.trans chosenX.1.symm),
      chosenV.2.1.trans (chosenW.2.1.trans chosenX.2.1.symm)⟩

theorem opp (r₁ : RootHit l I H t) (r₂ : RootHit l J H u) (lk : Links l H)
    (vt : View t v) (wu : View u x) (p : Place) :
    ∃ a, Trail p l a v ∧ Trail p l a x ∧
      SignerLog.Scan.TargetStages.Retry.SameCells l p v x a ∧
      Signer.Scan.Lower.label (Signer.Scan.Attached.lower l) (Signer.Scan.Attached.Route.row p l) a v =
        Signer.Scan.Lower.label (Signer.Scan.Attached.lower l) (Signer.Scan.Attached.Route.row p l) a x := by
  obtain ⟨a,tv,tx,same,_,_⟩ := opp_with_chosen r₁ r₂ lk vt wu p
  refine ⟨a,tv,tx,same,?_⟩
  unfold Signer.Scan.Lower.label
  rw [same.lo,same.hi]

#print axioms opp_with_chosen
#print axioms opp
end Alias29.U2752.LogHeap.Logical
