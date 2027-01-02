import VerifierReferenceChildren

namespace Alias29.U2752.Verifier.Reference.Selected
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
open Uniform2752.CountScreen hiding row
open Uniform2752.Digest (Accepted)
open Uniform2753.CountScreen (Row)
open PairWrite (Ends)
open FoldRound (Node)
set_option autoImplicit false

variable {h : Hash} {a : Accepted} {k l : Fin 4} {w : Wire.Sig2752 k}
  {v : Draw.Entry l.val} {i : Fin 9} {xs Y : Ends} {st n : ℕ} {x z : Node}

set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

def Agree (n : ℕ) (xs Y : Ends) := ∀ j, j < n → xs j = Y j

def PlainRun (h : Hash) (q : ChainDigit.Address) : ℕ → ℕ → Node → Node → Prop
  | _, 0, x, z => x = z
  | st, n+1, x, z => PlainRun h q (st+1) n (ChainDigit.advance (h (q.query st x))) z

theorem PlainRun.run {q : ChainDigit.Address} (f : PlainRun h q st n x z) :
    evalWithAnswerFn h (ChainDigit.ideal q st n x) = z := by
  induction n generalizing st x with
  | zero =>
    rw [ChainDigit.ideal,evalWithAnswerFn_pure]
    exact f
  | succ n ih =>
    rw [PlainRun] at f
    rw [ChainDigit.ideal,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery]
    exact ih f

theorem Agree.pair (e : Agree (PairWrite.need l i) xs Y) (n : ℕ) :
    Absorb.pair l xs ((layer l.val).schedule i n) =
      Absorb.pair l Y ((layer l.val).schedule i n) := by
  let b := (layer l.val).schedule i n
  have len := PairWrite.used_mono (PairWrite.oddRow l)
    (show b+1 ≤ PairWrite.slots l i from Absorb.schedule l i n)
  rw [← PairWrite.used_next,(PairWrite.active l i).2.2.1] at len
  let j := PairWrite.used (PairWrite.oddRow l) b
  let pad := PairWrite.padding (PairWrite.oddRow l) b
  change j + PairWrite.takeCount pad ≤ PairWrite.need l i at len
  change (xs j,PairWrite.right xs j pad) = (Y j,PairWrite.right Y j pad)
  unfold PairWrite.takeCount at len
  unfold PairWrite.right
  split_ifs at len ⊢
  · exact Prod.ext (e j (by omega)) rfl
  · exact Prod.ext (e j (by omega)) (e (j+1) (by omega))

def Filled (h : Hash) (l : Fin 4) (i : Fin 9) (Y : Ends) (q : FoldRound.Address) :
    ℕ → ℕ → Node → Node → Prop
  | _, 0, x, z => x = z
  | st, n+1, x, z => Filled h l i Y q (st+1) n
      (FoldRound.result (h (Absorb.query l i Y q st n x))) z

theorem Filled.run {q : FoldRound.Address} (f : Filled h l i Y q st n x z)
    (e : Agree (PairWrite.need l i) xs Y) : Absorb.ideal h l i xs q st n x = z := by
  induction n generalizing st x with
  | zero =>
    rw [Absorb.ideal_zero]
    exact f
  | succ n ih =>
    rw [Filled] at f
    rw [Absorb.ideal_step,Absorb.query,e.pair n]
    exact ih f

structure Columns (h : Hash) (a : Accepted) (w : Wire.Sig2752 k) (l : Fin 4)
    (v : Draw.Entry l.val) (Y : Ends) : Prop where
  plain : ∀ j, j < (layer l.val).plain →
    PlainRun h ⟨l.val,(DrawEntry.tree a l).toNat,DrawEntry.leaf a l,j⟩
      (Plain.start l v j) (Plain.digit l v j) (LayerFields.marks w l j) (Y j)
  filled : ∀ i : Fin 9, Filled h l i Y
    ⟨l.val,(DrawEntry.tree a l).toNat,DrawEntry.leaf a l,Absorb.index l i.val⟩
    (Absorb.start l v i) (Absorb.digit l v i) (BitVec.ofNat 129 (PairsEnd.tip w l i))
    (Y (Absorb.index l i.val))

theorem Columns.append (c : Columns h a w l v Y) (i : Fin 9)
    (e : Agree (Absorb.index l i.val) xs Y) :
    Agree (Absorb.index l (i.val+1)) (PairsEnd.append h a w l v i xs) Y := by
  have need : PairWrite.need l i ≤ Absorb.index l i.val := by
    unfold PairWrite.need Absorb.index Row.delay
    split_ifs <;> omega
  have fin := (c.filled i).run (xs := xs) (fun j hj => e j (lt_of_lt_of_le hj need))
  intro j hj
  have step : Absorb.index l (i.val+1) = Absorb.index l i.val + 1 := by
    unfold Absorb.index
    omega
  rw [step] at hj
  simp only [PairsEnd.append,fin,Absorb.put]
  split
  · subst j
    rfl
  · exact e j (by omega)

def Remaining : ℕ → List (Fin 9) → Prop
  | j, [] => j = 9
  | j, i::is => j = i.val ∧ Remaining (j+1) is

theorem Columns.fold (c : Columns h a w l v Y) (is : List (Fin 9)) {j : ℕ}
    (order : Remaining j is) (e : Agree (Absorb.index l j) xs Y) :
    Agree (Absorb.index l 9) (is.foldl (fun ys i => PairsEnd.append h a w l v i ys) xs) Y := by
  induction is generalizing j xs with
  | nil =>
    change j = 9 at order
    subst j
    exact e
  | cons i is ih =>
    rw [Remaining] at order
    obtain ⟨rfl,rest⟩ := order
    exact ih rest (c.append i e)

theorem Columns.ends (c : Columns h a w l v Y) :
    Agree (Absorb.index l 9) (PairsEnd.endpoints h a w l v) Y := by
  have order : Remaining 0 (List.finRange 9) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact c.fold _ order (xs := FirstPlain.endpoints h a w l v)
    (fun j hj => (c.plain j hj).run)

def tipPacket (a : Accepted) (w : Wire.Sig2752 k) (l : Fin 4) (Y : Ends) : Leaf.Packet :=
  ⟨l,DrawEntry.tree a l,DrawEntry.leaf a l,w.leafNonce l,
    Y (Leaf.first l),Y (Leaf.first l+1),Y (Leaf.first l+2)⟩

theorem Columns.packet {sig : Wire.Sig2752 (Descriptors.profileIndex a)}
    (c : Columns h a sig l v Y) :
    LayerBudget.packet h a sig l v = tipPacket a sig l Y := by
  have span : Leaf.first l + 2 < Absorb.index l 9 := by
    unfold Leaf.first Absorb.index
    omega
  simp only [LayerBudget.packet,tipPacket,c.ends (Leaf.first l) (by omega),
    c.ends (Leaf.first l+1) (by omega),c.ends (Leaf.first l+2) span]

theorem Columns.tip {sig : Wire.Sig2752 (Descriptors.profileIndex a)}
    (c : Columns h a sig l v Y) :
    (LayerBudget.node h a sig l v).extractLsb' 0 128 =
      (LeafAnswer.node l (evalWithAnswerFn h (tipPacket a sig l Y).run)).extractLsb' 0 128 := by
  rw [LayerBudget.node,c.packet]

end Alias29.U2752.Verifier.Reference.Selected
