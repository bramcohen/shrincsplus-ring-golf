import SignLogUpperAtom2752
import SignLogPacketClass2752

/-! Place the HT packets in the installed nondraw coordinate set. -/
noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.UpperModel
open Alias29.Shortage (Ans)
open Uniform2752.JoinTails (Fixed Site widths moduli)
open Uniform2752.CountScreen (data)
open Uniform2752.CapRowBounds (rowMod label120)
open ShrincsGolfCandidate.Match (cntS)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
open OwnerModel (labelDec label_mod label_low lhs rhs separate includeBoth)
open ShrincsGolf
open Uniform2752.Digest (Place)
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open LogRows (Header drawSplit digit upperDigits payload upper_bound)
set_option exponentiation.threshold 600

open Alias29.U2752.SignerLog.Scan.TargetStages.Packets (w0 w1 tree_row)
open Alias29.U2752.MaskClasses (row2752)
open Alias29.U2752.OfferClass (packet word0_toNat)
open Uniform2752.Reuse.Mask (treeAddr)

theorem Atom.words (l : Inputs) (k : Fin 3) (p : Place) (a : Atom) :
    w0 (a.query l k p) = a.word l k ∧ w1 (a.query l k p) = upperDigits p k.castSucc := by
  simp only [w0,w1,unpackWord,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,
    Atom.read,Nat.mul_zero,Nat.pow_zero,Nat.div_one,Nat.mul_one]
  exact ⟨(a.parts l k p).1,(a.parts l k p).2.1⟩

theorem address (p : Place) (k : Fin 3) :
    treeAddr k.val (upperDigits p k.castSucc) = some (LogRows.addr (index k).val p) := by
  fin_cases k
  · exact LogRows.decode p 1
  · exact LogRows.decode p 2
  · exact LogRows.decode p 3

theorem Atom.row (l : Inputs) (k : Fin 3) (p : Place) (a : Atom) :
    row2752 (a.query l k p) = some (LogRows.addr (index k).val p) := by
  obtain ⟨hw,ht⟩ := a.words l k p
  obtain ⟨_,tag,lay,kind⟩ := a.fields l k
  rw [tree_row (q := a.query l k p) rfl (by rw [hw]; exact tag) (by rw [hw]; exact kind)
    (by rw [hw,lay]; exact k.isLt),hw,ht,lay]
  exact address p k

variable {D : Finset Query} {k : Fin 3} {p : Place}
    (h : Header D (index k) p (digit p (index k)) (upperDigits p (index k)))
    (one : ∀ q : Query, q.1 = 0 → q ∈ D)

theorem Atom.member (l : Inputs) (k : Fin 3) (p : Place) (a : Atom) :
    (⟨a.query l k p, one _ rfl⟩ : D) ∈ LogRows.R D (index k).val p := by
  refine ⟨Nat.le_of_lt_succ (index k).isLt, a.row l k p, fun key => ?_⟩
  have eq : w0 (a.query l k p) / 4096 % 16 = 3 := key.2
  rw [(a.words l k p).1, (a.fields l k).2.2.1] at eq
  exact (Nat.ne_of_lt k.isLt) eq

def Atom.coord (one : ∀ q : Query, q.1 = 0 → q ∈ D)
    (l : Inputs) (k : Fin 3) (p : Place) (a : Atom) : LogRows.R D (index k).val p :=
  ⟨⟨a.query l k p,one _ rfl⟩,a.member one l k p⟩

theorem Atom.not_draw (l : Inputs) (a : Atom) :
    a.coord one l k p ∉ Set.range h.draw := by
  rintro ⟨j,eq⟩
  have w := congrArg (fun d : LogRows.R D (index k).val p => w0 d.val.val) eq
  change w0 (packet (index k).val (digit p (index k)) (upperDigits p (index k)) (payload j)) =
    w0 (a.query l k p) at w
  rw [(a.words l k p).1,w0,packet,query_word 1 (by decide) _ (by decide),
    word0_toNat (index k).isLt h.leaf] at w
  have := (a.fields l k).2.1
  omega

def Atom.cell (h : Header D (index k) p (digit p (index k)) (upperDigits p (index k)))
    (one : ∀ q : Query, q.1 = 0 → q ∈ D) (l : Inputs) : Atom ↪ (drawSplit h.draw).N where
  toFun a := ⟨a.coord one l k p,a.not_draw h one l⟩
  inj' := by
    intro a b e
    exact Atom.query_inj l k p (congrArg (fun d : (drawSplit h.draw).N => d.val.val.val) e)

#print axioms Atom.words
#print axioms address
#print axioms Atom.row
#print axioms Atom.member
#print axioms Atom.not_draw
end Uniform2752.GiveUp.LogRows.Orders.UpperModel
end
