import SignLogUpperHeaders2752
import SignLogA5RecordBounds2752

/-! Exact physical query, answer and merge equations. See SignLogUpperHeap2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
open Signer.Scan.Attached (Layer)
open LowerFrames (w count choose)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (upperDigits)
open Uniform2752.GiveUp.LogRows.Orders
open UpperModel (Atom)
open Alias29.Shortage (Ans)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 600

open Signer.Scan.Attached.Route.LowerCall.Tip (query words reply)

variable {l : Layer} {I : Inputs} {H : Heap} {p : Place} {s : MachineState}

structure Loaded (l : Layer) (I : Inputs) (p : Place) : Prop where
  tree : I.tree.toNat = upperDigits p (layerNumber l).castSucc
  bits : ∀ j, j < leaves l → ∀ k ∈ [2,5,8], (I.triple j k).toNat < 2

def leaf (a : TipAt l I H s) : Fin 1024 :=
  ⟨tipLeaf l H, Nat.lt_of_lt_of_le a.leaf_lt (by cases l <;> decide)⟩

def nonce (a : TipAt l I H s) : Fin 8 :=
  ⟨H.top.recs.length,by
    have room := a.room
    rw [Traverse.tip_capacity a.tip a.here.active.2] at room
    exact Nat.lt_of_lt_of_le room (by cases l <;> decide)⟩

theorem first_word (u : Loaded l I p) (a : TipAt l I H s) :
    (tipHeaderH l I H).toNat = (Atom.first (leaf a) (nonce a)).word (load I) (layerNumber l) := by
  have base := tip_header_base l _ a.tip a.here.active.2
  have bits := u.bits _ a.leaf_lt
  have lt : tipLeaf l H < 1024 := (leaf a).isLt
  have small : (LowerFrames.header l H.active (LowerFrames.origin l H.active)
      (LowerFrames.level l H.active)).toNat < 2^33 := by
    rw [base]
    unfold tipLeaf at lt
    omega
  rw [tipHeaderH,insert_flags _ _ _ _ _ small (nonce a).isLt (bits 2 (by simp))
    (bits 5 (by simp)) (bits 8 (by simp)),base]
  rw [Atom.word,flags I (leaf a) bits] <;> rfl

theorem first_query (u : Loaded l I p) (a : TipAt l I H s) :
    TopHash.packet (tipWordsH l I H) =
      (Atom.first (leaf a) (nonce a)).query (load I) (layerNumber l) p :=
  read_query (tipWordsH l I H) I (layerNumber l) p (.first (leaf a) (nonce a))
    (first_word u a) u.tree rfl

theorem second_query (u : Loaded l I p) (a : TipAt l I H s) (v : Ans) :
    query (tipHeaderH l I H) I.tree v =
      (Atom.again (leaf a) (nonce a) v).query (load I) (layerNumber l) p :=
  read_query (Signer.Scan.Attached.Route.LowerCall.Tip.words (tipHeaderH l I H) I.tree v) I (layerNumber l) p (.again (leaf a) (nonce a) v)
    (repeat_header _ _ _ _ _ v (first_word u a)) u.tree (six_answer v)

def readTip (k : Fin 3) (z : Atom → Ans) (j : Fin 1024) (n : Fin 8) : Ans :=
  let a := z (.first j n)
  if k = 0 then a else z (.again j n a)

theorem tip_answer (u : Loaded l I p) (a : TipAt l I H s) (h : Hash) :
    tipAnswerH l I h H = readTip (layerNumber l) (h ∘ Atom.query (load I) (layerNumber l) p)
      (leaf a) (nonce a) := by
  rw [tipAnswerH,first_query u a]
  cases l with
  | ht0 => rfl
  | ht1 => simp only [reply,second_query u a] <;> rfl
  | ht2 => simp only [reply,second_query u a] <;> rfl

theorem pair_query (u : Loaded l I p) (H : Heap) (i j d : ℕ) (hd : d < height l)
    (internal : H.active < count l / 2) (lo : 2^d ≤ H.active) (hi : H.active < 2^(d+1))
    (h : Fin 10) (f : Fin 1024) (eh : h.val = height l-1-d) (ef : f.val = H.active-2^d)
    (x y : Label) (ex : value (H.leftRec i) = x.val) (ey : value (H.rightRec j) = y.val) :
    pairQuery l I H i j = (Atom.merge h f x y).query (load I) (layerNumber l) p := by
  refine read_query (pairWord l I H i j) I (layerNumber l) p (.merge h f x y) ?_ u.tree ?_
  · rw [pairWord, merge_header l _ d hd internal lo hi, Atom.word, eh, ef]
  · exact (six_pair (H.leftRec i) (H.rightRec j)).trans (by rw [ex,ey] <;> rfl)

#print axioms first_word
#print axioms first_query
#print axioms second_query
#print axioms tip_answer
#print axioms pair_query
end Alias29.U2752.LogHeap.Logical.Upper
