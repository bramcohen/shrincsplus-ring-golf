import LocalRecordStart2752
import Wire2752Sig
import Uniform2752ScreenCensus

/-! LocalRecordRecovery2752.md. The same 41 recovered opposite words
and the literal implications at the reached endpoints bind one signed return. -/
namespace Short2755.Primary.RootGame.Alias29.Event
open _root_.Short2755.Primary.RootGame.Alias29
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Cover
open _root_.Alias29.Digest (Ticket)
open _root_.Alias29.U2752.Wire (Sig2752 pack fields pack_toNat pathMod)
open _root_.Alias29.U2752.Verifier (pathQuotient)
open Uniform2752.CountScreen (newCT)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550

namespace LocalBinding
variable {H : Type} {k : Fin 3} {a : H → Ticket} {τ : Ticket} {p : Fin 4}

structure Opposite where
  top : BitVec 128
  leaf : Fin 4 → BitVec 128
  edge : Fin 36 → BitVec 128

structure Reads (o : Opposite) (w : Sig2752 p) : Prop where
  top : w.top.val = o.top.toNat / 2^19 / 5 / 75723
  leaf : ∀ i, (w.leaf i).val = (o.leaf i).toNat / newCT i.val
  edge : ∀ i, (w.path i).val = pathQuotient (pathMod p i) (o.edge i).toNat

theorem signed (S : Steps k a τ) (w v : Sig2752 p) (o : Opposite)
    (left : Reads o w) (right : Reads o v)
    (salt : w.salt.val = v.salt.val)
    (upper : ∀ i : Fin 131, 46 ≤ i.val → (w.marks i).val = (v.marks i).val)
    (lastTip : w.lastTip.val = v.lastTip.val)
    (nonce : ∀ i, (w.leafNonce i).val = (v.leafNonce i).val)
    (mate : ∀ i : Fin 131, i.val < 46 →
      S.Id i.val (Sibling (path k τ) i.val) (cutDeg τ i.val) →
      (w.marks i).val = (v.marks i).val)
    (guardEq : S.Id 45 ((path k τ).site 46) (S.At 45) → w.guard.val = v.guard.val)
    (ring : S.Id 1 ((path k τ).site 2) (S.At 1) → w.ringNonce.val = v.ringNonce.val) :
    pack w = pack v := by
  have zeros := rows_inv (path k τ) (Mem k a S.A) S.Id S.At S.actStep S.pairStep S.start
  have active (j : ℕ) (hj : j ≤ 45) :=
    (unary_run (Mem k a S.A) S.Id j ((path k τ).site (j+1)) (S.At j)
      (S.actStep j hj) (zeros j hj).1 _ le_rfl).1
  have marks : (fun i : Fin 131 => (w.marks i).val) = (fun i => (v.marks i).val) := by
    funext i
    rcases lt_or_ge i.val 46 with hi | hi
    · have hj : i.val ≤ 45 := by omega
      exact mate i hi (unary_run (Mem k a S.A) S.Id i.val (Sibling (path k τ) i.val)
        (cutDeg τ i.val) (S.mateStep i.val hj) (zeros i.val hj).2.1 _ le_rfl).1
    · exact upper i hi
  have eq : fields w = fields v := by
    unfold fields
    rw [salt,guardEq (active 45 le_rfl),marks,lastTip,funext nonce,
      ring (active 1 (by decide)),left.top,right.top,funext left.leaf,funext right.leaf,
      funext left.edge,funext right.edge]
  apply BitVec.eq_of_toNat_eq
  rw [(pack_toNat w).1,(pack_toNat v).1,eq]

#print axioms signed
end LocalBinding
end Short2755.Primary.RootGame.Alias29.Event
