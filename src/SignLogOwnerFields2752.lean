import SignLogOwnerAtom2752

/-! Header fields for membership in the owner row.
See SignLogOwnerPorts2752.md. -/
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

inductive Fields (n w t : ℕ) : Prop where
  | ring (tag : w % 256 = 231) (pos : w / 256 = n)
      (deg : 1 ≤ t / 256 % 64 ∧ t / 256 % 64 ≤ 8) (row : t / 2^26 % 64 < 2)
  | tip (tag : w % 65536 = 1280) (pos : t % 2^48 = n)
  | merge (tag : w % 65536 = 1536) (pos : t = n)

theorem ringFields (r : Wire.Ring) :
    Fields r.p.val (r.packet % 2^64) (r.packet / 2^64 % 2^64) := by
  have := r.p.isLt
  have := r.degree.isLt
  have := r.nonce.isLt
  have := r.site.isLt
  have := r.row.isLt
  unfold Wire.Ring.packet Wire.Ring.serial
  apply Fields.ring <;> omega

theorem tipFields (r : Wire.Root) :
    Fields r.p.val (r.packet % 2^64) (r.packet / 2^64 % 2^64) := by
  have := (Wire.hi r.x).isLt
  have := (Wire.hi r.y).isLt
  have := r.p.isLt
  have := r.owner.isLt
  unfold Wire.Root.packet
  apply Fields.tip <;> omega

theorem mergeFields (p : Wire.Place) (h : Fin 5) (j : Fin 32) (x y : Endpoint) :
    let a := Wire.upper p (.merge h j) x y
    Fields p.val (a % 2^64) (a / 2^64 % 2^64) := by
  have := (Wire.hi x).isLt
  have := (Wire.hi y).isLt
  have := p.isLt
  dsimp only [Wire.upper,Wire.header,Wire.second]
  apply Fields.merge <;> omega

theorem Atom.fields (p : Place) (a : Atom) :
    Fields (Keys.pos p) (firstWord (a.query p)) (secondWord (a.query p)) := by
  rw [Atom.first,Atom.second]
  cases a with
  | ring r i d n x y => exact ringFields ⟨Wire.widen (position p),r,i,d,n,x,y⟩
  | tip o x y => exact tipFields ⟨Wire.widen (position p),o,x,y⟩
  | merge h j x y => exact mergeFields (position p) h j (widen x) (widen y)

theorem Fields.not_offer {n w t : ℕ} (d : Fields n w t) : w % 256 ≠ 4 := by
  cases d <;> omega

theorem Fields.unframed {n w t : ℕ} (d : Fields n w t) : w ≠ 3 := by
  cases d <;> omega

theorem Fields.not_key {n w t : ℕ} (d : Fields n w t) : w % 256 < 2 → w / 2^12 % 16 ≠ 3 := by
  cases d <;> omega

#print axioms ringFields
#print axioms tipFields
#print axioms mergeFields
#print axioms Atom.fields
#print axioms Fields.not_offer
#print axioms Fields.unframed
#print axioms Fields.not_key
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
