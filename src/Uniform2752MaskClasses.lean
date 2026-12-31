import Uniform2752OfferClass
import Uniform2754CallsUpper
namespace Alias29.U2752.MaskClasses
open ShrincsGolf
open ShrincsGolfCandidate.S2795.Wire (mkQuery unpackWord query_word)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Alias29.U2752.PacketClassifier (classifyQuery classifyWords PacketKind)
open Alias29.U2752.OfferClass (offerOf offerWords)
open Uniform2752.Reuse.Mask (Addr treeAddr Classes)
open Uniform2754.Calls.Wire (Place Channel upper hi lo)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
def posAddr (n : ℕ) : Option Addr :=
 if h : n / 2 ^ 9 % 1024 < 992 ∧ n / 2 ^ 28 < 412 then
  some (.leaf (⟨n % 512, Nat.mod_lt _ (by decide)⟩, ⟨n / 2 ^ 9 % 1024, h.1⟩,
   ⟨n / 2 ^ 19 % 512, Nat.mod_lt _ (by decide)⟩, ⟨n / 2 ^ 28, h.2⟩))
 else none
def placeOf (k : PacketKind) (q : Query) : Option ℕ :=
 match k with
 | .ringUnary => some ((unpackWord q.2 0).toNat / 256)
 | .ringQuarter => some ((unpackWord q.2 0).toNat / 256)
 | .ringHalf => some ((unpackWord q.2 0).toNat / 256)
 | .bgsOwnerRoot _ => some ((unpackWord q.2 1).toNat % 2 ^ 48)
 | .bgsMerkle _ _ => some (unpackWord q.2 1).toNat
 | _ => none
def inG : PacketKind → Prop
 | .prf => True
 | .wotsChain _ _ _ _ _ => True
 | .htLeafFirst l _ _ => l = 3
 | .htLeafAgain l _ _ => l = 3
 | .htMerkle l _ _ _ _ => l = 3
 | .pkMerge => True
 | .pkRepeat0 => True
 | .pkRepeat1 => True
 | _ => False
def G2752 : Set Query := {q | inG (classifyQuery q)}
theorem offerOf_class {q : Query} {o : OfferClass.Offer} (h : offerOf q = some o) :
  ∃ n, classifyQuery q = .offer n := by
 unfold offerOf at h
 split_ifs at h with h1 h2
 unfold classifyQuery
 rw [if_neg h1, if_neg h2]
 unfold offerWords at h
 split_ifs at h with h3
 have t1 : (unpackWord q.2 0).toNat % 256 ≠ 231 := by omega
 have t2 : (unpackWord q.2 0).toNat % 256 ≠ 1 := by omega
 refine ⟨(unpackWord q.2 0).toNat / 4096 % 16 % 4, ?_⟩
 simp [classifyWords, h3.1]
def judgeAddr2752 (o : OfferClass.Offer) : Option Addr :=
 if o.layer = 0 then posAddr (o.leaf % 512 + 512 * o.parent) else OfferClass.judgeAddr o
def offerAddr2752 (q : Query) : Option Addr := (offerOf q).bind judgeAddr2752
def htOfKind : PacketKind → Option Addr
 | .htLeafFirst l n _ => treeAddr l n
 | .htLeafAgain l n _ => treeAddr l n
 | .htMerkle l n _ _ _ => treeAddr l n
 | _ => none
def kindRow (k : PacketKind) (q : Query) : Option Addr :=
 (htOfKind k).orElse fun _ => (offerAddr2752 q).orElse fun _ => (placeOf k q).bind posAddr
def row2752 (q : Query) : Option Addr := kindRow (classifyQuery q) q
theorem placeOf_G {k : PacketKind} (h : inG k) (q : Query) : placeOf k q = none := by
 cases k <;> simp_all [inG, placeOf]
theorem htOfKind_G {k : PacketKind} (h : inG k) : htOfKind k = none := by
 cases k <;> simp_all [inG, htOfKind, treeAddr]
set_option linter.constructorNameAsVariable false in
theorem hG : ∀ q ∈ G2752, row2752 q = none := by
 intro q hq
 rw [G2752, Set.mem_setOf_eq] at hq
 unfold row2752
 generalize hk : classifyQuery q = k at hq ⊢
 have ho : offerAddr2752 q = none := by
  cases e : offerOf q with
  | none => simp only [offerAddr2752, e, Option.bind_none]
  | some o =>
    obtain ⟨n, hn⟩ := offerOf_class e
    rw [hk] at hn
    subst hn
    exact hq.elim
 unfold kindRow
 rw [htOfKind_G hq, ho, placeOf_G hq q]
 rfl
def classes2752 : Classes := ⟨row2752, G2752, hG⟩
#print axioms hG
end
end Alias29.U2752.MaskClasses
