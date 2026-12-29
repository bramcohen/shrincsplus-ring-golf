import SignGiveUpCover2752
import Uniform2752MaskOwnerWitness

/-! The row classes for the output-only stage program. See SignTargetStages2752.md. -/
namespace Alias29.U2752.Signer.Scan.TargetStages
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open Alias29.Contest.SaltWire
open Alias29.U2752.MaskClasses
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
  {d | k ≤ 3 ∧ row2752 d.val = some (addr k p)}

theorem addr_rank (k : ℕ) (p : Place) (hk : k ≤ 3) : (addr k p).rank = k := by
  interval_cases k <;> rfl

theorem addr_eq (k : ℕ) (p q : Place) : addr k p = addr k q ↔ Shares k p q := by
  rcases k with _|_|_|k <;> simp only [addr, Shares, Addr.leaf.injEq,
    Addr.branch.injEq, Addr.suffix.injEq, Addr.top.injEq]

theorem apart (D : Finset Query) : RegionsApart (R D) := by
  rintro k j p q d ⟨hk,hp⟩ ⟨hj,hq⟩
  have e := Option.some.inj (hp.symm.trans hq)
  have eq : k = j := (addr_rank k p hk).symm.trans
    ((congrArg Addr.rank e).trans (addr_rank j q hj))
  subst j
  exact ⟨rfl,(addr_eq k p q).mp e⟩

theorem address (D : Finset Query) : RegionsAddr (R D) := by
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
  have h := hd.2
  rw [← e,tag_row _ (.inr (message_tag s sa))] at h
  cases h

theorem noSeedR (s : MachineState) (k : ℕ) (p : Place) (d : D) (hd : d ∈ R D k p) :
    d.val ≠ seed s := by
  intro e
  have h := hd.2
  rw [e,seed_row] at h
  cases h

/-- Extra fixed inputs are the loss, mark and group dependencies. -/
def C (s : MachineState) (extra : Set D) : Set D :=
  {d | d.val = seed s ∨ d.val ∈ G2752 ∨ (∃ p, d.val ∈ deepAt p) ∨ d ∈ extra}

structure Fixed (s : MachineState) (extra : Set D) : Prop where
  outside : ∀ d ∈ extra, row2752 d.val = none
  avoids : ∀ d ∈ extra, d.val ∉ Set.range (message s)

theorem Fixed.disjoint {s : MachineState} {extra : Set D} (f : Fixed s extra)
    (k : ℕ) (p : Place) : Disjoint (R D k p) (C s extra) := by
  apply Set.disjoint_left.mpr
  intro d hd hc
  have closed : row2752 d.val = none := by
    rcases hc with e | g | ⟨u,hu⟩ | x
    · rw [e,seed_row]
    · exact hG _ g
    · exact deep_classes_none u _ hu
    · exact f.outside d x
  exact Option.noConfusion (closed.symm.trans hd.2)

theorem Fixed.noMsgC {s : MachineState} {extra : Set D} (f : Fixed s extra)
    (d : D) (hd : d ∈ C s extra) : d.val ∉ Set.range (message s) := by
  rintro ⟨sa,e⟩
  rcases hd with a | g | ⟨p,hp⟩ | x
  · exact seed_ne s sa (e.trans a)
  · change inG (classifyQuery d.val) at g
    rw [← e] at g
    rcases tag_class _ (.inr (message_tag s sa)) with r | r <;> rw [r] at g <;> exact g
  · obtain ⟨n,h,_⟩ := hp
    rw [← e] at h
    have ne : (unpackWord (message s sa).2 0).toNat % 256 ≠ 231 := by
      rw [message_tag]; decide
    simp [deepPlace, ne] at h
  · exact f.avoids d x ⟨sa,e⟩

end
end Alias29.U2752.Signer.Scan.TargetStages
