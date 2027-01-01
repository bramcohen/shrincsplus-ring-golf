import R3uMiss2752
import SignLogUpperCell2752

/-! See R3uIssue2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open ShrincsGolf Alias29.U2754.Images
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (addr digit upperDigits payload)
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (Atom index number model)
open Alias29.U2752.LogHeap.Logical (Inputs)
open Alias29.U2752.LogHeap.Logical.Upper (load)
open Alias29.U2752.OfferClass (packet word0_toNat)
open Alias29.U2752.SignerLog.Scan.TargetStages.Packets (w0)
open ShrincsGolfCandidate.S2795.Wire (query_word)
variable {D : Finset Query} (hb : Bank.book ⊆ D) (k : Fin 3) (p : Place)

def paidCell (I : Inputs) (x : Atom) : Cell D (addr (index k).val p) :=
  ⟨⟨x.query (load I) k p,hb (Bank.included rfl)⟩,x.row (load I) k p⟩

theorem not_drawn (I : Inputs) (x : Atom) :
    (decoder hb (addr (index k).val p)).idx (paidCell hb k p I x) = none := by
  cases e : (decoder hb (addr (index k).val p)).idx (paidCell hb k p I x) with
  | none => rfl
  | some j =>
    let a := addr (index k).val p
    have eq := ((decoder hb a).exact_iff _ _).mp e
    have w := congrArg (fun d : Cell D a => w0 d.val.val) eq
    change w0 (packet (header a).layer (header a).leaf (header a).parent (payloadWords j)) =
      w0 (x.query (load I) k p) at w
    rw [(x.words (load I) k p).1,w0,packet,query_word 1 (by decide) _ (by decide),
      word0_toNat (header a).hl (header a).hi] at w
    have := (x.fields (load I) k).2.1
    have := (header a).hl
    omega

def paidEmbedding (I : Inputs) : Atom ↪ (decoder hb (addr (index k).val p)).split.N where
  toFun x := ⟨paidCell hb k p I x,not_drawn hb k p I x⟩
  inj' := by
    intro x y eq
    exact Atom.query_inj (load I) k p (congrArg
      (fun d : (decoder hb (addr (index k).val p)).split.N => d.val.val.val) eq)

def fullBlock {a : Addr} (v : Cell D a → Ans) (h : ShrincsGolf.Hash) : Prop :=
  ∀ j, v j = h j.val.val

variable {v : Cell D (addr (index k).val p) → Ans} {h : ShrincsGolf.Hash}

theorem block_atoms (I : Inputs) (all : fullBlock v h) (x : Atom) :
    ((decoder hb (addr (index k).val p)).split.equiv v).1 (paidEmbedding hb k p I x) =
      h (x.query (load I) k p) :=
  all (paidCell hb k p I x)

theorem block_replies (all : fullBlock v h) (j : Index) :
    h (packet (index k).val (digit p (index k)) (upperDigits p (index k)) (payload j)) =
      wireAnswer (decoder hb (addr (index k).val p)).split v j := by
  let a := addr (index k).val p
  rw [wireAnswer,decode_reindex,all _]
  change _ = h (packet (header a).layer (header a).leaf (header a).parent
    (payloadWords (toSigner.symm j)))
  rw [payload_reindex]
  unfold a
  fin_cases k <;> rfl

#print axioms not_drawn
#print axioms block_atoms
#print axioms block_replies
end Uniform2752.Reuse.Mask.LogRows
end
