import Uniform2752MaskLayout
/-!
# The 2,752 judge-draw packets and their class

Ground truth: generators/sign_image_2752.py `offer(a, l)` (lines 304–322). The packet is 64 bytes
(one block) at GROUP with
  word 0 = (S[4328+8l] << 12) | (4 + 256 l),   word 1 = S[4320] >> SHIFT[l],
  words 2–5 = x12, x13, x15, x16 (the ordered children),   words 6, 7 = 0,
where SHIFT = [9, 19, 28, 37] (line 40) and S[4320] is the owner position
p = a + 2^9 b + 2^19 c + 2^28 d.

* `words`, `packet l leaf parent x`: that query (`mkQuery 1`).
* `Offer`, `offerWords`, `offerOf`: the class keeping judge layer (bits 8–11 of word 0), leaf
  (word 0 >> 12) and parent (word 1). `PacketClassifier.classifyWords` keeps only `.offer`
  of bits 12–15, which for these packets is the leaf field mod 16, not the judge layer.
* `offerOf_packet`: for `l < 4`, `leaf < 2^52` (no truncation in the shift) and `parent < 2^64`,
  `offerOf (packet l leaf parent x) = some ⟨l, leaf, parent⟩`.
* `classify_packet`: `classifyQuery (packet l leaf parent x) = .offer (leaf % 16 % 4)`.
* `judgeAddr`: the block of a judge-ℓ draw (FailureScope §2's table): ℓ = 0 the owner
  `p = leaf + 512 parent`; ℓ = 1 the HT0 tree `leaf + 1024 parent`; ℓ = 2, 3 the HT1, HT2 tree
  `leaf + 512 parent`. `offerAddr q := (offerOf q).bind judgeAddr`.
-/
namespace Alias29.U2752.OfferClass
open ShrincsGolf
open ShrincsGolfCandidate.S2795.Wire (mkQuery unpackWord query_word)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Alias29.U2752.PacketClassifier (classifyQuery classifyWords PacketKind frame_none classify_mk)
open Uniform2752.Reuse.Mask (Addr treeAddr)
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- The eight words of the judge-`l` packet (sign_image_2752.py offer()). -/
def words (l leaf parent : ℕ) (x : Fin 4 → BitVec 64) : ℕ → BitVec 64
  | 0 => BitVec.ofNat 64 (leaf * 4096 + (4 + 256 * l))
  | 1 => BitVec.ofNat 64 parent
  | 2 => x 0
  | 3 => x 1
  | 4 => x 2
  | 5 => x 3
  | _ => 0

def packet (l leaf parent : ℕ) (x : Fin 4 → BitVec 64) : Query :=
  mkQuery 1 (by decide) (words l leaf parent x)

structure Offer where
  layer : ℕ
  leaf : ℕ
  parent : ℕ
  deriving DecidableEq

def offerWords (w0 w1 : ℕ) : Option Offer :=
  if w0 % 256 = 4 ∧ w0 / 256 % 16 < 4 then some ⟨w0 / 256 % 16, w0 / 4096, w1⟩ else none

def offerOf (q : Query) : Option Offer :=
  if (frame q).isSome then none
  else if q.1 ≠ 0 then none
  else offerWords (unpackWord q.2 0).toNat (unpackWord q.2 1).toNat

theorem word0_toNat {l leaf : ℕ} (hl : l < 4) (hleaf : leaf < 2 ^ 52) (parent : ℕ)
    (x : Fin 4 → BitVec 64) :
    (words l leaf parent x 0).toNat = leaf * 4096 + (4 + 256 * l) := by
  simp only [words, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem offerOf_packet {l leaf parent : ℕ} (hl : l < 4) (hleaf : leaf < 2 ^ 52)
    (hp : parent < 2 ^ 64) (x : Fin 4 → BitVec 64) :
    offerOf (packet l leaf parent x) = some ⟨l, leaf, parent⟩ := by
  have h0 := word0_toNat hl hleaf parent x
  have hf : (words l leaf parent x 0).toNat ≠ 3 := by rw [h0]; omega
  unfold offerOf packet
  rw [frame_none _ hf]
  simp only [Option.isSome_none, Bool.false_eq_true, if_false]
  rw [if_neg (by simp [mkQuery]), query_word 1 (by decide) _ (by decide),
    query_word 1 (by decide) _ (by decide), h0]
  have h1 : (words l leaf parent x 1).toNat = parent := by
    simp only [words, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hp
  rw [h1]
  unfold offerWords
  have a : (leaf * 4096 + (4 + 256 * l)) % 256 = 4 := by omega
  have b : (leaf * 4096 + (4 + 256 * l)) / 256 % 16 = l := by omega
  have c : (leaf * 4096 + (4 + 256 * l)) / 4096 = leaf := by omega
  rw [if_pos ⟨a, by omega⟩, b, c]

theorem classify_packet {l leaf parent : ℕ} (hl : l < 4) (hleaf : leaf < 2 ^ 52)
    (x : Fin 4 → BitVec 64) :
    classifyQuery (packet l leaf parent x) = .offer (leaf % 16 % 4) := by
  have h0 := word0_toNat hl hleaf parent x
  have hf : (words l leaf parent x 0).toNat ≠ 3 := by rw [h0]; omega
  unfold packet
  rw [classify_mk _ hf, h0]
  have a : (leaf * 4096 + (4 + 256 * l)) % 256 = 4 := by omega
  have b : (leaf * 4096 + (4 + 256 * l)) / 4096 % 16 = leaf % 16 := by omega
  simp only [classifyWords, a, b]
  rfl

/-- The block of a judge draw (FailureScope §2's table and SHIFT = [9, 19, 28, 37]). -/
def judgeAddr (o : Offer) : Option Addr :=
  if o.layer = 0 then
    let p := o.leaf + 512 * o.parent
    if h : p % 512 < 512 ∧ p / 512 % 1024 < 992 ∧ p / 2 ^ 28 < 412 then
      some (.leaf (⟨p % 512, h.1⟩, ⟨p / 512 % 1024, h.2.1⟩, ⟨p / 2 ^ 19 % 512, Nat.mod_lt _ (by decide)⟩,
        ⟨p / 2 ^ 28, h.2.2⟩))
    else none
  else if o.layer = 1 then treeAddr 0 (o.leaf + 1024 * o.parent)
  else if o.layer = 2 then treeAddr 1 (o.leaf + 512 * o.parent)
  else if o.layer = 3 then treeAddr 2 (o.leaf + 512 * o.parent)
  else none

def offerAddr (q : Query) : Option Addr := (offerOf q).bind judgeAddr

/-- The HT2 judge draws (ℓ = 3, leaf = d, parent = 0) land in top d. -/
theorem offerAddr_top (d : Fin 412) (x : Fin 4 → BitVec 64) :
    offerAddr (packet 3 d.val 0 x) = some (.top d) := by
  unfold offerAddr
  rw [offerOf_packet (by decide) (by omega) (by decide)]
  simp only [Option.bind_some, judgeAddr]
  simp only [show (3:ℕ) ≠ 0 by decide, show (3:ℕ) ≠ 1 by decide, show (3:ℕ) ≠ 2 by decide,
    if_false, if_true, mul_zero, add_zero]
  exact Uniform2752.Reuse.Mask.treeAddr_top d

end
end Alias29.U2752.OfferClass
