import SignLogUpperModels2752

/-! See SignLogUpperModelParts2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

open Uniform2752.Digest (Place)
open UpperModel (Kit Atom Built AtPos combine full single double shortDec short_low firstAt twiceAt)
open OwnerModel (lhs rhs labelDec label_low)
open LowerFrames (leafIndex)
variable {p : Place} {Q : Type} {z : Q → Ans} {site : Fin 1024}
open UpperModel (Fits pair)

variable {agree : Label → Label → Bool} {o d m : ℕ}

theorem join_part (two : 2 ≤ a) (hi : a < count l / 2)
    (pos : 0 < o) (le : o ≤ n) (cap : capacity l a = n)
    (test : agrees (LogHeap.modulus l a) = agree)
    {L R : TreeModel Q Label} (left : AtTree l I h z (2*a) L)
    (right : AtTree l I h z (2*a+1) R) (apart : Disjoint L.region R.region)
    (pkt : Label × Label ↪ Q) (away : Disjoint (L.region ∪ R.region) (Set.range pkt))
    (read : ∀ (H : Heap) s i j, H.active = a → MatchAt l I H s i j →
      z (pkt (operands H i j)) = h (pairQuery l I H i j)) :
    AtTree l I h z a (TreeModel.joinNode agree o n le L R apart pkt away labelDec label_low) := by
  intro ys eval
  obtain ⟨xs,rs,lh,rh,eq,nd,lower⟩ :=
    (TreeModel.joinNode_evalPhys_eq_some agree o n le L R apart pkt away labelDec label_low
      z ys).mp eval
  have out : ys = (((localLine l a xs rs).allPairs).take n).map (fun e => labelDec (z (pkt e))) := by
    rw [localLine,test]
    exact eq
  have len := congrArg List.length out
  rw [List.length_map,List.length_take] at len
  refine Part.join (by omega : 1 ≤ a) ?_ (left xs lh) (right rs rh)
  refine ⟨by omega,by omega,nd,fun _ => by omega,?_,?_⟩
  · intro H s e tip
    have bad := tip.tip
    omega
  · intro H s i j e hit lookup
    have room := hit.room
    rw [e,cap] at room
    rw [out,List.getElem?_map,List.getElem?_take_of_lt room,lookup]
    change some (labelDec (z (pkt (operands H i j)))) = _
    rw [read H s i j e hit]

structure JoinPlace (l : Layer) (a d j m : ℕ) : Prop where
  two : 2 ≤ a
  internal : a < count l / 2
  atDepth : a = 2^d+j
  depth : d < height l
  offset : j < 2^d
  rank : m = height l-1-d

theorem JoinPlace.packet (loc : JoinPlace l a d j m) (mh : m < 10) (jh : j < 1024)
    (loaded : Loaded l I p) (eq : H.active = a) (i k : ℕ) :
    pairQuery l I H i k =
      (Atom.merge ⟨m,mh⟩ ⟨j,jh⟩ (operands H i k).1 (operands H i k).2).query
        (load I) (layerNumber l) p := by
  have idx := loc.atDepth
  have off := loc.offset
  have hi := loc.internal
  exact pair_query loaded H i k d loc.depth (by omega) (by omega)
    (by rw [Nat.pow_succ]; omega) ⟨m,mh⟩ ⟨j,jh⟩ loc.rank (by change j = H.active-2^d; omega)
    (valOf (H.leftRec i)) (valOf (H.rightRec k)) rfl rfl

theorem models_pair {shape : UpperModel.Shape} {dec : Ans → Label} (A B : Kit shape dec)
    (out : UpperModel.Shape) (le : o ≤ n)
    (ok : ∀ {Q : Type} {L R : TreeModel Q Label}, Fits L shape → Fits R shape →
      ∀ (apart : Disjoint L.region R.region) (pkt : Label × Label ↪ Q)
        (away : Disjoint (L.region ∪ R.region) (Set.range pkt)),
      Fits (TreeModel.joinNode agree o n le L R apart pkt away labelDec label_low) out)
    (loc : JoinPlace l a d j m) (mh : m < 10) (jh : j < 1024)
    (pos : 0 < o) (cap : capacity l a = n) (test : agrees (LogHeap.modulus l a) = agree)
    (P : AtPos A.Port m (2*j)) (S : AtPos B.Port m (2*j+1))
    (left : Models l (2*a) A P.run) (right : Models l (2*a+1) B S.run) :
    Models l a (pair A B agree o n le out ok) (combine m j mh jh P S).run := by
  intro Q z e I p h loaded read
  have ltree := left z (lhs (lhs e)) I p h loaded (fun x => read (.inl (.inl x)))
  have rtree := right z (rhs (lhs e)) I p h loaded (fun x => read (.inl (.inr x)))
  let X := A.build (lhs (lhs e))
  let Y := B.build (rhs (lhs e))
  have disj := OwnerModel.separate (lhs e) X.inside Y.inside
  have both := OwnerModel.includeBoth (lhs e) X.inside Y.inside
  have away := OwnerModel.separate e both Set.Subset.rfl
  refine join_part loc.two loc.internal pos le cap test ltree rtree disj (rhs e) away ?_
  intro H s i k eq _
  rw [loc.packet mh jh loaded eq]
  exact read (.inr (operands H i k))

#print axioms join_part
#print axioms JoinPlace.packet
#print axioms models_pair
end Alias29.U2752.LogHeap.Logical.Upper
