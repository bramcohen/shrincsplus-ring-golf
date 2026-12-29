import WirePackSalt
import VerifierReference2752

/-! A digest and typed fields determined by the signature bytes
and the message. The profile is selected by the same HASH that the
verifier issues before unpacking. -/
namespace Alias29.U2752.Verifier.Reference
open ShrincsGolf OracleComp
open Uniform2752.Digest (Accepted good)
open Descriptors (profileIndex)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 440000

structure Decoded (h : Hash) (m : Message) where
  digest : Accepted
  fields : Wire.Sig2752 (profileIndex digest)
  reply : h (msg fields.salt.val m) = digest.val

variable {h : Hash} {m : Message} {pk : PublicKey} {bytes : Bytes 2752}

private def atDigest (h : Hash) (pk : PublicKey) (bytes : Bytes 2752) (x : BitVec 256) :=
  if g : good x then
    let a : Accepted := ⟨x,g⟩
    (Wire.unpack (profileIndex a) bytes).bind fun w => candidate h a w pk
  else none

private theorem at_digest (h : Hash) (m : Message) (pk : PublicKey) (bytes : Bytes 2752) :
    compute h (m,pk,bytes) = atDigest h pk bytes (Locate.answer h (m,pk,bytes)) := rfl

private theorem decode_some (a : Accepted) :
    atDigest h pk bytes a.val =
      (Wire.unpack (profileIndex a) bytes).bind fun w => candidate h a w pk := by
  cases a with
  | mk x g => exact dif_pos g

namespace Decoded

def encode (d : Decoded h m) := Wire.pack d.fields

theorem answer (d : Decoded h m) (pk : PublicKey) :
    Locate.answer h (m,pk,d.encode) = d.digest.val :=
  (Locate.answer_pack h d.fields (m,pk,d.encode) rfl).trans d.reply

theorem injective : Function.Injective (@encode h m) := by
  intro d e eq
  have same : d.digest = e.digest := by
    apply Subtype.ext
    rw [← d.answer 0, ← e.answer 0, eq]
  cases d with
  | mk a w r =>
    cases e with
    | mk b v s =>
      cases same
      have : w = v := Wire.pack_injective _ eq
      cases this
      rfl

private theorem read (a : Accepted) (w : Wire.Sig2752 (profileIndex a))
    (reply : Locate.answer h (m,pk,bytes) = a.val)
    (wire : Wire.pack w = bytes) :
    compute h (m,pk,bytes) = candidate h a w pk := by
  have parsed := (Wire.unpack_eq_some_iff _ _ _).mpr wire
  rw [at_digest,reply,decode_some,parsed,Option.bind_some]

theorem computed (d : Decoded h m) (pk : PublicKey) :
    compute h (m,pk,d.encode) = candidate h d.digest d.fields pk :=
  read d.digest d.fields (d.answer pk) rfl

theorem result (d : Decoded h m) (pk : PublicKey) :
    let r := evalWithAnswerFn h (images2752.run .verify (m,pk,d.encode))
    (r.output = some () ↔ candidate h d.digest d.fields pk = some pk) ∧
    (r.output = none ↔ candidate h d.digest d.fields pk ≠ some pk) ∧
    (r.output = some () → r.compressions = 2257) := by
  have out := verify h (m,pk,d.encode)
  have eq := d.computed pk
  have ok : compute h (m,pk,d.encode) = some pk ↔
      candidate h d.digest d.fields pk = some pk := ⟨eq.symm.trans,eq.trans⟩
  exact ⟨out.1.trans ok,out.2.1.trans (not_congr ok),out.2.2⟩

end Decoded

private theorem decoded_of_hit {root : PublicKey} {x : BitVec 256}
    (hit : atDigest h pk bytes x = some root) :
    ∃ (a : Accepted) (w : Wire.Sig2752 (profileIndex a)),
      x = a.val ∧ Wire.pack w = bytes ∧ candidate h a w pk = some root := by
  by_cases g : good x
  · let a : Accepted := ⟨x,g⟩
    rw [decode_some a] at hit
    obtain ⟨w,ok,key⟩ := Option.bind_eq_some_iff.mp hit
    exact ⟨a,w,rfl,(Wire.unpack_eq_some_iff _ _ _).mp ok,key⟩
  · rw [atDigest,dif_neg g] at hit
    contradiction

private theorem reply_of_pack (a : Accepted) (w : Wire.Sig2752 (profileIndex a))
    (e : Locate.answer h (m,pk,bytes) = a.val) (wire : Wire.pack w = bytes) :
    h (msg w.salt.val m) = a.val :=
  (Locate.answer_pack h w (m,pk,bytes) wire.symm).symm.trans e

theorem candidate_iff {root : PublicKey} :
    compute h (m,pk,bytes) = some root ↔
    ∃ d : Decoded h m, d.encode = bytes ∧ candidate h d.digest d.fields pk = some root := by
  constructor
  · intro hit
    obtain ⟨a,w,e,b,c⟩ := decoded_of_hit ((at_digest h m pk bytes).symm.trans hit)
    exact ⟨⟨a,w,reply_of_pack a w e b⟩,b,c⟩
  · rintro ⟨d,rfl,ok⟩
    exact (d.computed pk).trans ok

/-- Every accepted byte string comes from exactly one typed record
with its message-derived digest and a matching candidate. -/
theorem accepted_iff :
    (evalWithAnswerFn h (images2752.run .verify (m,pk,bytes))).output = some () ↔
    ∃! d : Decoded h m, d.encode = bytes ∧ candidate h d.digest d.fields pk = some pk := by
  refine (verify h (m,pk,bytes)).1.trans ?_
  refine (candidate_iff (h := h) (m := m) (bytes := bytes) (pk := pk) (root := pk)).trans ?_
  exact ⟨fun ⟨d,w⟩ => ⟨d,w,fun e v => Decoded.injective (v.1.trans w.1.symm)⟩,
    ExistsUnique.exists⟩

#print axioms Decoded.injective
#print axioms Decoded.computed
#print axioms Decoded.result
#print axioms candidate_iff
#print axioms accepted_iff
end Alias29.U2752.Verifier.Reference
