import SignLogOwnerFields2752

/-! Embed the physical packet arguments into the nondraw factor.
See SignLogOwnerPorts2752.md. -/
noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open ShrincsGolf
open Uniform2754.Calls
open Uniform2752.Digest (Place)
open Alias29.U2752.SignerLog
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 600

open Alias29.U2752.PacketClassifier (PacketKind classifyWords classifyQuery)
open Alias29.U2752.MaskClasses (posAddr row2752 kindRow htOfKind placeOf offerAddr2752)
open Alias29.U2752.OfferClass (offerOf offerWords packet word0_toNat)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg words)
open Uniform2752.KeyTreeSep (KeyWord)
open LogRows (Header drawSplit payload)

theorem position_row (p : Place) : posAddr (Keys.pos p) = some (.leaf p) := by
  have e := LogRows.decode p 0
  change posAddr (p.1.val % 512 + 512 * LogRows.upperDigits p 0) = some (.leaf p) at e
  rw [Nat.mod_eq_of_lt p.1.isLt] at e
  exact e

theorem ring_kind {w t : ℕ} (tag : w % 256 = 231)
    (deg : 1 ≤ t / 256 % 64 ∧ t / 256 % 64 ≤ 8) (row : t / 2^26 % 64 < 2) :
    classifyWords w t = .ringQuarter ∨ classifyWords w t = .ringHalf ∨
      classifyWords w t = .ringUnary := by
  simp only [classifyWords,tag,if_true]
  split
  · exact .inl rfl
  split
  · exact .inr (.inl rfl)
  right
  right
  rw [if_pos (by omega)]

theorem tip_kind {w : ℕ} (t : ℕ) (tag : w % 65536 = 1280) :
    classifyWords w t = .bgsOwnerRoot (w / 65536 % 4096) := by
  have low : w % 256 = 0 := by omega
  have k : w / 256 % 16 = 5 := by omega
  have m : w ≠ 0x80003200 := by omega
  have r : w % 2^33 ≠ 0x80003a00 := by omega
  have r' : w % 8589934592 ≠ 0x80003a00 := by omega
  simp [classifyWords,low,k,m,r,r']

theorem merge_kind {w : ℕ} (t : ℕ) (tag : w % 65536 = 1536) :
    classifyWords w t = .bgsMerkle (w / 2^28 % 32) (w / 65536 % 4096) := by
  have low : w % 256 = 0 := by omega
  have k : w / 256 % 16 = 6 := by omega
  have m : w ≠ 0x80003200 := by omega
  have r : w % 2^33 ≠ 0x80003a00 := by omega
  have r' : w % 8589934592 ≠ 0x80003a00 := by omega
  simp [classifyWords,low,k,m,r,r']

theorem Fields.locate {q : Query} {n : ℕ} (d : Fields n (firstWord q) (secondWord q)) :
    let k := classifyWords (firstWord q) (secondWord q)
    htOfKind k = none ∧ placeOf k q = some n := by
  dsimp only
  cases d with
  | ring tag pos deg row =>
    rcases ring_kind tag deg row with e|e|e <;> rw [e] <;> exact ⟨rfl,congrArg some pos⟩
  | tip tag pos => rw [tip_kind _ tag]; exact ⟨rfl,congrArg some pos⟩
  | merge tag pos => rw [merge_kind _ tag]; exact ⟨rfl,congrArg some pos⟩

theorem Fields.no_frame {q : Query} {n : ℕ} (d : Fields n (firstWord q) (secondWord q)) :
    frame q = none := by
  cases e : frame q with
  | none => rfl
  | some p =>
    have m := frame_eq.mp e
    have a := query_word 1 (by decide) (words p.1 p.2) (j := 0) (by decide)
    unfold msg at m
    rw [m] at a
    exact (d.unframed (by unfold firstWord; rw [a]; rfl)).elim

theorem Atom.row (p : Place) (a : Atom) : row2752 (a.query p) = some (.leaf p) := by
  let q := a.query p
  have d := a.fields p
  have k : classifyQuery q = classifyWords (firstWord q) (secondWord q) := by
    unfold classifyQuery q
    rw [d.no_frame]
    rfl
  have off : offerAddr2752 q = none := by
    have no : offerWords (firstWord q) (secondWord q) = none :=
      if_neg (fun z => d.not_offer z.1)
    have eo : offerOf q = offerWords (firstWord q) (secondWord q) := by
      unfold offerOf q
      rw [d.no_frame]
      rfl
    rw [offerAddr2752,eo,no]
    rfl
  change kindRow (classifyQuery q) q = _
  rw [k,kindRow,d.locate.1,off,d.locate.2]
  exact position_row p

theorem Atom.member {D : Finset Query} (one : ∀ q : Query, q.1 = 0 → q ∈ D)
    (p : Place) (a : Atom) :
    (⟨a.query p,one _ rfl⟩ : D) ∈ LogRows.R D 0 p :=
  ⟨by decide,a.row p,fun key => (a.fields p).not_key key.1 key.2⟩

variable {D : Finset Query} {p : Place} {b c : ℕ}
    (h : Header D 0 p b c) (one : ∀ q : Query, q.1 = 0 → q ∈ D)

def Atom.coord (one : ∀ q : Query, q.1 = 0 → q ∈ D) (p : Place) (a : Atom) :
    LogRows.R D 0 p := ⟨⟨a.query p,one _ rfl⟩,a.member one p⟩

theorem Atom.not_draw (a : Atom) : a.coord one p ∉ Set.range h.draw := by
  rintro ⟨j,eq⟩
  have w := congrArg (fun d : LogRows.R D 0 p => firstWord d.val.val) eq
  change firstWord (packet 0 b c (payload j)) = firstWord (a.query p) at w
  apply (a.fields p).not_offer
  rw [← w,firstWord,packet,query_word 1 (by decide) _ (by decide),
    word0_toNat (by decide) h.leaf]
  omega

def Atom.cell (h : Header D 0 p b c) (one : ∀ q : Query, q.1 = 0 → q ∈ D) : Atom ↪ (drawSplit h.draw).N where
  toFun a := ⟨a.coord one p,a.not_draw h one⟩
  inj' := by
    intro a b e
    exact Atom.query_inj p (congrArg (fun d : (drawSplit h.draw).N => d.val.val.val) e)

#print axioms position_row
#print axioms ring_kind
#print axioms tip_kind
#print axioms merge_kind
#print axioms Fields.locate
#print axioms Fields.no_frame
#print axioms Atom.row
#print axioms Atom.member
#print axioms Atom.not_draw
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
end
