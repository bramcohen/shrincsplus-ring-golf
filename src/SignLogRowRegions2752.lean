import Uniform2752KeyTreeLayer
import SignGiveUpCover2752
import Uniform2752MaskOwnerWitness

/-! Address projections for the failure-log signer. -/
namespace Uniform2752.GiveUp.LogRows
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open Alias29.Contest.SaltWire
open Alias29.U2752 Alias29.U2752.MaskClasses
open Uniform2752.KeyTreeSep (KeyWord not_keyWord_message)
open Alias29.U2752.PacketClassifier (classifyQuery classifyWords)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Uniform2752.Reuse.Mask (Addr deepAt deepPlace deep_classes_none)
open Uniform2752.GiveUp.Phys (RegionsApart RegionsAddr)
open Uniform2752.SignRows (Shares)
open Uniform2752.Digest (Place)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

def addr : ℕ → Place → Addr
  | 0, p => .leaf p
  | 1, p => .branch p.2
  | 2, p => .suffix p.2.2
  | _, p => .top p.2.2.2

def R (D : Finset Query) (k : ℕ) (p : Place) : Set D :=
  {d | k ≤ 3 ∧ row2752 d.val = some (addr k p) ∧ ¬ KeyWord d.val}

theorem addr_rank (k : ℕ) (p : Place) (hk : k ≤ 3) : (addr k p).rank = k := by
  interval_cases k <;> rfl

theorem addr_eq (k : ℕ) (p q : Place) : addr k p = addr k q ↔ Shares k p q := by
  rcases k with _|_|_|k <;> simp only [addr, Shares, Addr.leaf.injEq,
    Addr.branch.injEq, Addr.suffix.injEq, Addr.top.injEq]

theorem regionsApart (D : Finset Query) : RegionsApart (R D) := by
  rintro k j p q d ⟨hk,hp,_⟩ ⟨hj,hq,_⟩
  have e := Option.some.inj (hp.symm.trans hq)
  have eq : k = j := (addr_rank k p hk).symm.trans
    ((congrArg Addr.rank e).trans (addr_rank j q hj))
  subst j
  exact ⟨rfl,(addr_eq k p q).mp e⟩

theorem regionsAddr (D : Finset Query) : RegionsAddr (R D) := by
  intro k p q h
  unfold R
  rw [(addr_eq k p q).mpr h]

private theorem tag_class (q : Query)
    (tag : (unpackWord q.2 0).toNat = 2 ∨ (unpackWord q.2 0).toNat = 3) :
    classifyQuery q = .framed ∨ classifyQuery q = .other := by
  unfold classifyQuery
  split
  · exact .inl rfl
  right
  split
  · rfl
  rcases tag with e | e <;> rw [e] <;> rfl

private theorem tag_row (q : Query)
    (tag : (unpackWord q.2 0).toNat = 2 ∨ (unpackWord q.2 0).toNat = 3) :
    row2752 q = none := by
  have c := tag_class q tag
  have e : offerAddr2752 q = none := by
    cases h : OfferClass.offerOf q with
    | none => simp only [offerAddr2752, h, Option.bind_none]
    | some o =>
      obtain ⟨n,hk⟩ := offerOf_class h
      rcases c with hc | hc <;> rw [hc] at hk <;> cases hk
  unfold row2752 kindRow
  rcases c with hc | hc <;> rw [hc, e] <;> rfl

theorem message_tag (s : MachineState) (sa : Salt) :
    (unpackWord (message s sa).2 0).toNat = 3 := by
  simp only [message, block, query_word 1 (by decide) _ (show 0 < 8*1 by decide)]
  rfl

theorem seed_row (s : MachineState) : row2752 (seed s) = none := by
  apply tag_row
  left
  simp only [seed, block, query_word 1 (by decide) _ (show 0 < 8*1 by decide)]
  rfl

variable {D : Finset Query}

theorem noMsgR (s : MachineState) (k : ℕ) (p : Place) (d : D) (hd : d ∈ R D k p) :
    d.val ∉ Set.range (message s) := by
  rintro ⟨sa,e⟩
  have h := hd.2.1
  rw [← e,tag_row _ (.inr (message_tag s sa))] at h
  cases h

theorem noSeedR (s : MachineState) (k : ℕ) (p : Place) (d : D) (hd : d ∈ R D k p) :
    d.val ≠ seed s := by
  intro e
  have h := hd.2.1
  rw [e,seed_row] at h
  cases h

def C (s : MachineState) (D : Finset Query) : Set D :=
  {d | KeyWord d.val ∨ (row2752 d.val = none ∧ d.val ∉ Set.range (message s))}

theorem common (s : MachineState) (k : ℕ) (p : Place) : Disjoint (R D k p) (C s D) := by
  apply Set.disjoint_left.mpr
  rintro d ⟨_,eq,off⟩ (key | ⟨un,_⟩)
  · exact off key
  · rw [un] at eq
    cases eq

theorem noMsgC (s : MachineState) (d : D) (hd : d ∈ C s D) :
    d.val ∉ Set.range (message s) := by
  rcases hd with key | h
  · rintro ⟨sa,e⟩
    rw [← e] at key
    exact not_keyWord_message s sa key
  · exact h.2

theorem key_mem (s : MachineState) (d : D) (hd : KeyWord d.val) : d ∈ C s D :=
  Or.inl hd

end
end Uniform2752.GiveUp.LogRows
