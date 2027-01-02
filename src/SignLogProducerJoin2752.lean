import SignLogLinkedCuts2752
import SignLogActualOffer2752

/-! Join one physical path to the typed cuts. See SignLogProducerJoin2752. -/
namespace Alias29.U2752.Verifier.Reference.Selected
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.Startup (Node)
open Alias29.U2752.Signer.Scan.PathWire.Selected (Opp)
open PathBudget (repeats start handoff)
open Uniform2752.Digest (Accepted)
open Descriptors (profileIndex)
open Uniform2752.CountScreen hiding row
open Keygen.RootPackets (Pair)
open FirstPlain (bits)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {h : Hash} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}
  {pk : PublicKey} {P : Fin 4 → Pair} {D : (l : Fin 4) → Draw.Entry l.val}
  {o : Opp} {T E : Fin 4 → Node} {B : Fin 4 → ℕ} {X Z V : Node}

def leafWord (a : Accepted) (l : Fin 4) := BitVec.ofNat 64 (DrawEntry.leaf a l)

structure Win (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a))
    (l : Fin 4) (p : Pair) (v : Draw.Entry l.val) (t : Node) (b : ℕ) : Prop where
  decoded : Draw.decode l.val (bits h a l p) = some v
  covered : (layer l.val).Covers v.word
  carry : v.carry = b % newCT l.val
  quotient : (w.leaf l).val = b / newCT l.val
  small : b < LayerCheck.radix l
  tip : (LayerBudget.node h a w l v).extractLsb' 0 128 = t

theorem Win.combo {l : Fin 4} {p : Pair} {v : Draw.Entry l.val} {t : Node} {b : ℕ}
    (f : Win h a w l p v t b) : LayerFields.combined w l v = b := by
  rw [LayerFields.combined,f.quotient,f.carry,Nat.mul_comm,Nat.div_add_mod]

theorem Win.pass {l : Fin 4} {p : Pair} {v : Draw.Entry l.val} {t : Node} {b : ℕ}
    (f : Win h a w l p v t b) : screen w l (bits h a l p) = some v :=
  screen_some.mpr ⟨f.decoded,f.combo.trans_lt f.small,f.covered⟩

theorem Win.inputs {l : Fin 4} {p : Pair} {v : Draw.Entry l.val} {t : Node} {b : ℕ}
    (f : Win h a w l p v t b) :
    children h a w l v = ⟨leafWord a l, DrawEntry.tree a l, t, BitVec.ofNat 128 b⟩ := by
  rw [children,f.tip,f.combo]
  rfl

structure Joined (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a))
    (pk : PublicKey) (o : Opp) (P : Fin 4 → Pair) (D : (l : Fin 4) → Draw.Entry l.val)
    (X Z : Node) (T E : Fin 4 → Node) (B : Fin 4 → ℕ) (V : Node) : Prop where
  first : PathMerge.parent (RootWords.answer a w h) = X
  owner : Owner h (profileIndex a) o (OwnerRoot.location a).val
    (repeats (profileIndex a) 0) (start (profileIndex a) 0) (LoadedPath.direction a) X Z
  last : Label (profileIndex a) o (handoff (profileIndex a) 0) Z
  initial : pairAt o (handoff (profileIndex a) 0)
    (LoadedPath.direction a >>> repeats (profileIndex a) 0) Z = P 0
  win : ∀ l, Win h a w l (P l) (D l) (T l) (B l)
  paths : ∀ l, Edges h (profileIndex a) o l (leafWord a l) (DrawEntry.tree a l)
    (T l) (BitVec.ofNat 128 (B l)) (E l)
  label : ∀ i : Fin 3, Label (profileIndex a) o (handoff (profileIndex a) i.succ) (E i.castSucc)
  next : ∀ i : Fin 3, pairAt o (handoff (profileIndex a) i.succ)
    (PathFull.direction (profileIndex a) i.castSucc (leafWord a i.castSucc)) (E i.castSucc) =
      P i.succ
  bound : V.toNat < 131 * 2^120
  field : w.top.val = V.toNat / 2^19 / (5 * 75723)
  mark : (Uniform2752.Digest.layout a).2.val = V.toNat / 2^19 / 5 % 75723
  low : (E 3).toNat % 2^19 = V.toNat % 2^19
  key : evalWithAnswerFn h (Alias29.Images.Pk.root (Last.ordered
    (PathFull.direction (profileIndex a) 3 (leafWord a 3)) (E 3) V)) = pk

theorem Joined.cuts (f : Joined h a w pk o P D X Z T E B V)
    (eq : w.path = o.fields (profileIndex a)) : Cuts h a w pk P D := by
  refine ⟨?_,fun l => (f.win l).pass,?_,?_⟩
  · rw [LoadedPath.labels,f.first,f.owner.ordered eq f.last,f.initial]
  · intro i
    dsimp only
    rw [(f.win i.castSucc).inputs,← f.next i]
    exact Edges.lower (i := i) (f.paths i.castSucc) eq (f.label i)
  · dsimp only
    rw [(f.win 3).inputs]
    exact (f.paths 3).top eq V f.bound f.field f.mark f.low f.key

#print axioms Win.combo
#print axioms Win.pass
#print axioms Win.inputs
#print axioms Joined.cuts
end Alias29.U2752.Verifier.Reference.Selected
