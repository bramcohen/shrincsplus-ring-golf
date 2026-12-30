import Mathlib.Data.Fintype.Sigma
import SignLogTarget2752
import SignGiveUpCover2752

/-! The row classes for the output-only stage program. See SignLogTarget2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open Alias29.Contest.SaltWire
open Alias29.U2752.MaskClasses
open Alias29.U2752.PacketClassifier (classifyQuery classifyWords)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Uniform2752.Reuse.Mask (Addr)
open Uniform2752.GiveUp.Phys (RegionsApart RegionsAddr)
open Uniform2752.SignRows (Shares)
open Uniform2752.Digest (Place)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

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

def C (s : MachineState) (D : Finset Query) : Set D :=
  {d | row2752 d.val = none ∧ d.val ∉ Set.range (message s)}

theorem noMsgC (s : MachineState) (d : D) (hd : d ∈ C s D) :
    d.val ∉ Set.range (message s) := hd.2

theorem disjointC (s : MachineState) (k : ℕ) (p : Place) :
    Disjoint (R D k p) (C s D) := by
  apply Set.disjoint_left.mpr
  intro d r c
  have impossible := c.1.symm.trans r.2
  cases impossible

open ShrincsGolf.Riscv OracleComp
open Uniform2752 Uniform2752.GiveUp.Phys
open Uniform2752.SignRows (Within within_mono within_bind within_pure)
open Alias29.U2752.KeygenPath (selfRunUntil)
open ShrincsGolfCandidate.S2795.Machine.Base (ExecCost)
def tableBound (N : ℕ) : Finset Query :=
  Finset.univ.image (fun x : (n : Fin N) × Fin (2^(8*(64*(n.val+1)))) =>
    (⟨x.1.val,BitVec.ofFin x.2⟩ : Query))
theorem mem_bound {N : ℕ} (q : Query) (ok : q.1 < N) : q ∈ tableBound N := by
  unfold tableBound
  rw [Finset.mem_image]
  exact ⟨⟨⟨q.1,ok⟩,q.2.toFin⟩,Finset.mem_univ _,rfl⟩

def Covers (D : Finset Query) : Prop := ∀ s : MachineState, hashInput s ∈ D

theorem enlargeN (D : Finset Query) (N : ℕ) (hN : 2^64 ≤ N) : ∃ E : Finset Query, D ⊆ E ∧ Covers E := by
  refine ⟨D ∪ tableBound N, Finset.subset_union_left, ?_⟩
  intro s
  apply Finset.mem_union_right
  apply mem_bound
  change (s.getReg .x11).toNat / 64 - 1 < N
  have h := (s.getReg .x11).isLt
  omega

theorem enlarge (D : Finset Query) : ∃ E : Finset Query, D ⊆ E ∧ Covers E :=
  enlargeN D _ le_rfl

variable {α : Type} {h : Hash}

theorem filter_within (P : Query → Prop) {A : Set Query} (x : OracleComp HashSpec α)
    (ok : Within A (Asked.projected P h) x) :
    Within {q | q ∈ A ∧ P q} h (Asked.restrict P x) := by
  induction x using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q k ih =>
    change q ∈ A ∧ Within A (Asked.projected P h) (k (Asked.projected P h q)) at ok
    change Within {q | q ∈ A ∧ P q} h (if P q then (HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>=
      fun a => Asked.restrict P (k a) else Asked.restrict P (k 0))
    by_cases e : P q
    · rw [if_pos e]
      rw [show Asked.projected P h q = h q by simp [Asked.projected, e]] at ok
      exact show (q ∈ A ∧ P q) ∧ Within {q | q ∈ A ∧ P q} h (Asked.restrict P (k (h q)))
        from ⟨⟨ok.1,e⟩,ih (h q) ok.2⟩
    · rw [if_neg e]
      rw [show Asked.projected P h q = 0 by simp [Asked.projected, e]] at ok
      exact ih 0 ok.2


theorem machine_within (cover : Covers D) (cut : MachineState → Prop) (k : ℕ)
    (s : MachineState) (g : Hash) : Within (↑D : Set Query) g (selfRunUntil image cut k s) := by
  have mapped {β : Type} (f : MachineState × ExecCost → β)
      {x : OracleComp HashSpec (MachineState × ExecCost)}
      (e : Within (↑D : Set Query) g x) : Within (↑D : Set Query) g (f <$> x) := by
    rw [map_eq_bind_pure_comp]
    exact within_bind _ _ e (within_pure _ _ _)
  induction k generalizing s with
  | zero => exact within_pure _ _ _
  | succ k ih =>
    simp only [selfRunUntil]
    split
    · exact within_pure _ _ _
    · split
      · exact within_pure _ _ _
      · split
        · apply within_bind
          · exact show hashInput s ∈ D ∧ True from ⟨cover s,trivial⟩
          · exact mapped _ (ih _)
        · exact within_pure _ _ _
      · split
        · exact within_pure _ _ _
        · exact mapped _ (ih _)

variable (sk : SecretKey) (m : Message) (s : MachineState)

theorem common_in {q : Query} (hq : q ∈ D) (ok : common q) : q ∈ liftD (C s D) := by
  refine ⟨hq,ok.2,?_⟩
  rintro ⟨r,e⟩
  change message s r = q at e
  subst q
  exact ok.1 (BitVec.eq_of_toNat_eq (message_tag s r))

theorem launch_within (cover : Covers D) (g : Hash) :
    Within (liftD (C s D)) g (launch sk m) := by
  have raw : ∀ t, Within (↑D : Set Query) t (startup sk m) := by
    intro t
    unfold startup
    exact within_bind _ _ (machine_within cover _ _ _ _) (within_pure _ _ _)
  refine within_mono ?_ _ (filter_within common _ (raw _))
  exact fun _ e => common_in s e.1 e.2

theorem segment_within (cover : Covers D) (p : Place) (j : ℕ) (hj : j ≤ 3)
    (f : MachineState → OracleComp HashSpec α)
    (bound : ∀ v g, Within (↑D : Set Query) g (f v)) :
    Within (liftD (C s D ∪ R D j p)) h (segment sk m (addr j p) f) := by
  unfold segment
  apply within_bind
  · exact within_mono (liftD_mono Set.subset_union_left) _ (launch_within sk m s cover _)
  · refine within_mono ?_ _ (filter_within (permitted (addr j p)) _ (bound _ _))
    rintro q ⟨hq,nm,eq⟩
    cases e : row2752 q with
    | some b => exact ⟨hq,Or.inr ⟨hj,e.trans (congrArg some (eq b e))⟩⟩
    | none => exact liftD_mono Set.subset_union_left (common_in s hq ⟨nm,e⟩)

end
end Alias29.U2752.SignerLog.Scan.TargetStages
