import Uniform2752MaskOwnerWitness
import Uniform2752ReaderDrawWords
import Uniform2752ReaderDrawInverse
import Uniform2754ImagesDomain

/-! ReaderShortListsLog2752 §1. The four splits use the same decoder
on the actual embedded J cells. No projection of a sign call is needed. -/
namespace Uniform2752.Reuse.Mask.LogRows
open ShrincsGolf Alias29.U2754.Images
open Alias29.U2752.OfferClass Alias29.U2752.MaskClasses Alias29.U2752.PacketClassifier
open Short2755.Primary.RootGame.FitsCert
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
attribute [local irreducible] frame classifyQuery offerOf

theorem Header.mem {a : Addr} (h : Header a) (i : Index) :
    row2752 (q_draw h.layer h.leaf h.parent i) = some a := by
  unfold row2752 q_draw
  rw [classify_packet h.hl h.hi]
  unfold kindRow offerAddr2752
  rw [offerOf_packet h.hl h.hi h.hp, Option.bind_some, h.row]
  rfl

variable {D : Finset Query} (hb : Bank.book ⊆ D)

abbrev Cell (D : Finset Query) (a : Addr) :=
  {j : D // classes2752.row j.val = some a}

private theorem classified {a : Addr} {q : Query} (e : row2752 q = some a) :
    classes2752.row q = some a := e

def drawEmb (a : Addr) (i : Index) : Cell D a :=
  ⟨⟨q_draw (header a).layer (header a).leaf (header a).parent i,
    hb (Bank.included rfl)⟩, classified ((header a).mem i)⟩

def decoder (a : Addr) : Decode (Cell D a) where
  emb := drawEmb hb a
  idx j := drawIdx (header a).layer (header a).leaf (header a).parent j.val.val
  exact_iff j i := by
    rw [drawIdx_iff]
    exact ⟨fun e => Subtype.ext (Subtype.ext e), fun e =>
      congrArg (fun k : Cell D a => k.val.val) e⟩

/-- Extend the nondraw assignment by zero outside its embedded block. -/
def readND (a : Addr) (p : (decoder hb a).split.N → Alias29.Shortage.Ans)
    (q : Query) : Alias29.Shortage.Ans :=
  if hd : q ∈ D then
    if hr : classes2752.row q = some a then
      let j : Cell D a := ⟨⟨q,hd⟩,hr⟩
      if hn : (decoder hb a).idx j = none then p ⟨j,hn⟩ else 0
    else 0
  else 0

theorem readND_cell (a : Addr) (p : (decoder hb a).split.N → Alias29.Shortage.Ans)
    (j : Cell D a) (hn : (decoder hb a).idx j = none) :
    readND hb a p j.val.val = p ⟨j,hn⟩ := by
  obtain ⟨⟨q,hd⟩,hr⟩ := j
  unfold readND
  rw [dif_pos hd, dif_pos hr]
  exact dif_pos hn

def spTop (d : Fin 412) : DrawSplit ((layoutDeep D).top.J d) :=
  (decoder hb (.top d)).split

def spSuffix (s : Tail) : DrawSplit ((layoutDeep D).suffix.J s) :=
  (decoder hb (.suffix s)).split

def spBranch (b : Branch) : DrawSplit ((layoutDeep D).branch.J b) :=
  (decoder hb (.branch b)).split

def spOwner (p : P) : DrawSplit ((layoutDeep D).leaf.J p) :=
  (decoder hb (.leaf p)).split

end
end Uniform2752.Reuse.Mask.LogRows
