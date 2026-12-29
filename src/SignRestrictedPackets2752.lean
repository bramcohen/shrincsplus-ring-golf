import SignRestrictedStages2752
import SignTargetTips2752

/-! Permission rules for owner and common packets. See SignTargetStages2752.md. -/
namespace Alias29.U2752.Signer.Scan.TargetStages
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (mkQuery unpackWord query_word)
open Alias29.U2752.MaskClasses
open Alias29.U2752.PacketClassifier (classifyQuery classifyWords classify_mk PacketKind)
open Alias29.U2752.OfferClass (offerOf)
open Uniform2752.Reuse.Mask (Addr)
open Uniform2752.Digest (Place)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000

theorem Judge.permit {q : Query} {u : Addr} (ok : Judge q u) : permitted u q :=
  ⟨ok.1,fun _ e => Option.some.inj (e.symm.trans ok.2)⟩

theorem common_permit {q : Query} (u : Addr) (g : q ∈ G2752)
    (nm : unpackWord q.2 0 ≠ 3) : permitted u q := by
  refine ⟨nm,?_⟩
  intro b e
  rw [hG q g] at e
  cases e

theorem chain_permit (u : Addr) (w : ℕ → Word)
    (desc : (w 0).toNat % 256 = 1 ∨
      ((w 0).toNat % 4096 = 0 ∧ (w 0).toNat / 4096 % 16 < 4)) :
    permitted u (mkQuery 1 le_rfl w) := by
  have ne : (w 0).toNat ≠ 3 := by omega
  apply common_permit
  · change inG (classifyQuery _)
    rw [classify_mk w ne]
    rcases desc with tag|⟨lo,layer⟩
    · simp [classifyWords, tag, inG]
    · have tag : (w 0).toNat % 256 = 0 := by omega
      have kind : (w 0).toNat / 256 % 16 = 0 := by omega
      have a : (w 0).toNat ≠ 0x80003200 := by omega
      have b : (w 0).toNat % 2^33 ≠ 0x80003a00 := by omega
      simp [classifyWords, tag, kind, layer, a, b, inG]
  · rw [query_word 1 (by decide) _ (by decide)]
    exact fun e => ne (congrArg BitVec.toNat e)

theorem owner_permit (p : Place) (w : ℕ → Word)
    (nm : (w 0).toNat ≠ 3)
    (ok : let k := classifyWords (w 0).toNat (w 1).toNat
          htOfKind k = none ∧ (∀ n, k ≠ .offer n) ∧
          (placeOf k (mkQuery 1 le_rfl w) = none ∨
            placeOf k (mkQuery 1 le_rfl w) = some (position p))) :
    permitted (.leaf p) (mkQuery 1 le_rfl w) := by
  have cls := classify_mk w nm
  obtain ⟨noHT,noOffer,pos⟩ := ok
  have off : offerOf (mkQuery 1 le_rfl w) = none := by
    cases e : offerOf (mkQuery 1 le_rfl w) with
    | none => rfl
    | some o =>
      obtain ⟨n,hn⟩ := offerOf_class e
      exact absurd (cls.symm.trans hn) (noOffer n)
  constructor
  · rw [query_word 1 (by decide) _ (by decide)]
    exact fun e => nm (congrArg BitVec.toNat e)
  intro b eb
  rw [row2752, cls, kindRow, noHT, offerAddr2752, off] at eb
  change (placeOf _ (mkQuery 1 le_rfl w)).bind posAddr = some b at eb
  rcases pos with h|h
  · rw [h] at eb
    cases eb
  · rw [h] at eb
    change posAddr (position p) = some b at eb
    rw [leaf_addr] at eb
    exact Option.some.inj eb.symm

theorem ring_permit (p : Place) (w : ℕ → Word) (tag : (w 0).toNat % 256 = 231)
    (pos : (w 0).toNat / 256 = position p) :
    permitted (.leaf p) (mkQuery 1 le_rfl w) := by
  apply owner_permit p w (by omega)
  simp only [classifyWords, tag, if_true]
  split_ifs <;> simp [htOfKind, placeOf, query_word 1 le_rfl w (j := 0) (by decide), pos]

theorem owner_tree_permit (p : Place) (w : ℕ → Word) (tag : (w 0).toNat % 256 = 0)
    (desc : ((w 0).toNat / 256 % 16 = 5 ∧ (w 1).toNat % 2^48 = position p) ∨
      ((w 0).toNat / 256 % 16 = 6 ∧ (w 1).toNat = position p)) :
    permitted (.leaf p) (mkQuery 1 le_rfl w) := by
  have a : (w 0).toNat ≠ 0x80003200 := by omega
  have b : (w 0).toNat % 2^33 ≠ 0x80003a00 := by omega
  apply owner_permit p w (by omega)
  rcases desc with ⟨kind,pos⟩|⟨kind,pos⟩ <;>
    simp [classifyWords, tag, kind, a, b, htOfKind, placeOf, query_word 1 le_rfl w (j := 1) (by decide), pos]

end
end Alias29.U2752.Signer.Scan.TargetStages
