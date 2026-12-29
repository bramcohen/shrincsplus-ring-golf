import VerifierCachedEnds
import Uniform2752RankList
import Wire2752Direct

/-! Executable evaluator for the 2,752-byte verification reference.
Keep each decoded row, its computed endpoints, and the signature
fields available without repeating earlier scans. -/
namespace Alias29.U2752.Verifier.Reference.Cached
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted good)
open Uniform2752.CountScreen hiding row
open Uniform2753.CountScreen (Row)
open Descriptors (profileIndex)
open Keygen.RootPackets (Pair)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

local instance (r : Row) (d : r.Word) : Decidable (r.Covers d) := by
  unfold Row.Covers
  infer_instance

def screen {k : Fin 4} (w : Wire.Sig2752 k) (l : Fin 4) (x : BitVec 144) :
    Option (Draw.Entry l.val) :=
  match Draw.decodeList l.val x with
  | none => none
  | some v => if LayerFields.combined w l v < LayerCheck.radix l ∧
      (layer l.val).Covers v.word then some v else none

theorem screen_eq {k : Fin 4} (w : Wire.Sig2752 k) (l : Fin 4) (x : BitVec 144) :
    screen w l x = Reference.screen w l x := by
  rw [screen, Draw.decodeList_eq]
  rfl

variable (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a))

def children (l : Fin 4) (v : Draw.Entry l.val) : Children :=
  let answer := evalWithAnswerFn h (packet h a w l v).run
  ⟨BitVec.ofNat 64 (DrawEntry.leaf a l), DrawEntry.tree a l,
    (LeafAnswer.node l answer).extractLsb' 0 128, BitVec.ofNat 128 (LayerFields.combined w l v)⟩

theorem children_eq (l : Fin 4) (v : Draw.Entry l.val) :
    children h a w l v = Reference.children h a w l v := by
  rw [children, packet_eq]
  rfl

def dispatch (l : Fin 4) (p : Pair) (next : Children → Option PublicKey) : Option PublicKey :=
  match screen w l (FirstPlain.bits h a l p) with
  | none => none
  | some v => next (children h a w l v)

theorem dispatch_eq (l : Fin 4) (p : Pair) (next : Children → Option PublicKey) :
    dispatch h a w l p next = Reference.dispatch h a w l p next := by
  simp only [dispatch, screen_eq, children_eq]
  rfl

def lower (i : Fin 3) (next : Pair → Option PublicKey) (p : Pair) :=
  dispatch h a w i.castSucc p fun c => path h w i c next

theorem lower_eq (i : Fin 3) (next : Pair → Option PublicKey) :
    lower h a w i next = Reference.lower h a w i next := by
  funext p
  exact dispatch_eq h a w _ p _

def last (pk : PublicKey) (p : Pair) : Option PublicKey :=
  dispatch h a w 3 p fun c =>
    (PathFull.top h w c.lf c.tree c.leaf c.sibling (Uniform2752.Digest.layout a).2 pk).value

theorem last_eq (pk : PublicKey) : last h a w pk = Reference.last h a w pk := by
  funext p
  exact dispatch_eq h a w _ p _

def candidate (pk : PublicKey) :=
  lower h a w 0 (lower h a w 1 (lower h a w 2 (last h a w pk))) (LoadedPath.labels a w h)

theorem candidate_eq (pk : PublicKey) : candidate h a w pk = Reference.candidate h a w pk := by
  simp only [candidate, lower_eq, last_eq]
  rfl

def compute (input : ShrincsGolf.Input size .verify) : Option PublicKey :=
  let x := Locate.answer h input
  if g : good x then
    let d : Accepted := ⟨x,g⟩
    (Wire.unpackDirect (profileIndex d) input.2.2).bind fun sig => candidate h d sig input.2.1
  else none

theorem compute_eq (input : ShrincsGolf.Input size .verify) :
    compute h input = Reference.compute h input := by
  unfold compute Reference.compute
  dsimp only
  split
  · rename_i g
    let d : Accepted := ⟨Locate.answer h input,g⟩
    simp only [candidate_eq]
    exact congrArg (fun o => Option.bind o fun sig => Reference.candidate h d sig input.2.1)
      (Wire.unpackDirect_eq (profileIndex d) input.2.2)
  · rfl

theorem verify (input : ShrincsGolf.Input images2752.sizes .verify) :
    let r := evalWithAnswerFn h (images2752.run .verify input)
    (r.output = some () ↔ compute h input = some input.2.1) ∧
    (r.output = none ↔ compute h input ≠ some input.2.1) ∧
    (r.output = some () → r.compressions = 2257) := by
  rw [show compute = Reference.compute from funext fun f => funext (compute_eq f)]
  exact Reference.verify h input

end Alias29.U2752.Verifier.Reference.Cached
