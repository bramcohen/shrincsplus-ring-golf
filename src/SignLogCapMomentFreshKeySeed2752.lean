import SignLogCapMomentStageFirstHit2752
import SignLogCapMomentFreshClass2752
import SignLogCapMomentHashCongr2752

namespace Alias29.U2752.LogCap.Price.FreshStageStops
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (sub)
open Uniform2752.Digest (Mark)
open Finset Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {D : Finset Query} {α : Type}
variable (sk : SecretKey) (top : OracleComp HashSpec α) (m : Message)

def keySeedDom (g₀ : D → BitVec 256) : Finset D :=
  domTr (keyView top (m, g₀)) ∪ univ.filter fun q : D =>
    (q : Query) = SaltWire.seed (entryOf sub sk ((m, g₀) : Sample D))

private theorem mem_key_domain (g : D → BitVec 256) (q : D) :
    q ∈ domTr (keyView top (m, g)) ↔ (q : Query) ∈ keyRead top (m, g) := by
  by_cases read : (q : Query) ∈ keyRead top (m, g) <;> simp [domTr, keyView, read]

theorem keySeed_agree {g₀ g : D → BitVec 256}
    (h : Cyl (keySeedDom sk top m g₀) (fun q => g₀ q.val) g) :
    keyRead top (m, g) = keyRead top (m, g₀) ∧ keyView top (m, g) = keyView top (m, g₀) ∧
      hashOf ((m, g) : Sample D) (SaltWire.seed (entryOf sub sk ((m, g₀) : Sample D))) =
      hashOf ((m, g₀) : Sample D) (SaltWire.seed (entryOf sub sk ((m, g₀) : Sample D))) := by
  have key := keyView_eq_of_cyl top m g₀ g
    (fun q => h ⟨q.val, mem_union_left _ q.property⟩)
  refine ⟨key.1, key.2, ?_⟩
  let seed := SaltWire.seed (entryOf sub sk ((m, g₀) : Sample D))
  change hashOf ((m, g) : Sample D) seed = hashOf ((m, g₀) : Sample D) seed
  by_cases covered : seed ∈ D
  · let q : D := ⟨seed, covered⟩
    have in_dom : q ∈ keySeedDom sk top m g₀ :=
      mem_union_right _ (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    exact (hashOf_mem (x := (m, g)) q).trans
      ((h ⟨q, in_dom⟩).trans (hashOf_mem (x := (m, g₀)) q).symm)
  · rw [hashOf_out covered, hashOf_out covered]

variable (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
variable (mark0 : Message → (D → Option (BitVec 256)) → Mark)

theorem seeded_traceCyl (abort : Test) (pass : ℕ → Test) (i : ℕ) (j : Level) (g₀ : D → BitVec 256)
    (terminal : ∀ g, ¬ runOpen sub sk (m, g) CYCLE_LIMIT)
    (coverage : ∀ n g, n ≤ CYCLE_LIMIT → ∀ q ∈ readBefore sub sk m n g, q ∈ D) :
    let exec := fun (g : D → BitVec 256) (n : ℕ) => runAt sub sk (m, g) n
    let tree := keyedView tree0 top
    let mark := keyedView mark0 top
    let scan := scanTime sk tree mark m i
    StageTraceCyl sub sk tree mark top m i j (keySeedDom sk top m g₀) (fun q => g₀ q.val)
      (tree (m, g₀)) (mark (m, g₀)) (times exec scan abort pass)
      (succeeds exec scan abort pass 0) (succeeds exec scan abort pass 1)
      (succeeds exec scan abort pass 2) := by
  let tree := keyedView tree0 top
  let mark := keyedView mark0 top
  let S := keySeedDom sk top m g₀
  refine traceCyl_of_first_hits abort pass sk tree mark m i top j S (fun q => g₀ q.val)
    (tree (m, g₀)) (mark (m, g₀)) terminal coverage ?_ ?_ ?_ ?_
  · intro g₁ g₂ h₁ h₂
    have first := (keySeed_agree sk top m h₁).1
    have second := (keySeed_agree sk top m h₂).1
    refine ⟨first.trans second.symm, ?_⟩
    intro q hq
    apply mem_union_left
    exact (mem_key_domain top m g₀ q).mpr (first ▸ hq)
  · intro g h
    have view := (keySeed_agree sk top m h).2.1
    exact ⟨congrArg (tree0 m) view, congrArg (mark0 m) view⟩
  · intro k _ n _ g₁ g₂ h₁ h₂ execution l fs
    have first := (keySeed_agree sk top m h₁).2
    have second := (keySeed_agree sk top m h₂).2
    have view := first.1.trans second.1.symm
    have state := congrArg Riscv.Execution.state execution
    have seed := first.2.trans second.2.symm
    change LogCap.ScanAt (entryOf sub sk ((m, g₀) : Sample D)) (tree0 m (keyView top (m, g₁)))
        (hashOf (m, g₁)) (mark0 m (keyView top (m, g₁))) fs k l (runAt sub sk (m, g₁) n).state ↔
      LogCap.ScanAt (entryOf sub sk ((m, g₀) : Sample D)) (tree0 m (keyView top (m, g₂)))
        (hashOf (m, g₂)) (mark0 m (keyView top (m, g₂))) fs k l (runAt sub sk (m, g₂) n).state
    rw [view, state]
    exact ⟨scanAt_congr seed, scanAt_congr seed.symm⟩
  · intro g₁ g₂ h₁ h₂
    have seed := (keySeed_agree sk top m h₁).2.2.trans (keySeed_agree sk top m h₂).2.2.symm
    exact index_congr seed i

theorem keySeedDom_subset_transcript {i : ℕ} {g₀ : D → BitVec 256}
    (seed : FreshCut.SeedSeen sk top m tree0 mark0 i g₀) : keySeedDom sk top m g₀ ⊆
      domTr (transcript sub sk (keyedView tree0 top) (keyedView mark0 top) top i (m, g₀)) := by
  intro q mem
  apply (mem_domTr_transcript sub sk (keyedView tree0 top) (keyedView mark0 top) top m i g₀ q).mpr
  rcases mem_union.mp mem with key | extra
  · exact Or.inr ((mem_key_domain top m g₀ q).mp key)
  · have same := (mem_filter.mp extra).2
    change (q : Query) = SaltWire.seed (zM sk m) at same
    rw [same]
    rcases seed with outside | seen
    · exact False.elim (outside (same ▸ q.property))
    · exact seen

theorem keySeed_cyl_of_transcript {i : ℕ} {g₀ g : D → BitVec 256}
    (seed : FreshCut.SeedSeen sk top m tree0 mark0 i g₀)
    (same : transcript sub sk (keyedView tree0 top) (keyedView mark0 top) top i (m, g) =
      transcript sub sk (keyedView tree0 top) (keyedView mark0 top) top i (m, g₀)) :
    Cyl (keySeedDom sk top m g₀) (fun q => g₀ q.val) g := by
  intro q
  have mem := keySeedDom_subset_transcript sk top m tree0 mark0 seed q.property
  have seen := (mem_domTr_transcript sub sk (keyedView tree0 top) (keyedView mark0 top) top m i g₀ q.val).mp mem
  have at_q := congrFun same q.val
  unfold transcript at at_q
  rw [if_pos seen] at at_q
  split at at_q
  · exact Option.some.inj at_q
  · cases at_q

#print axioms keySeed_agree
#print axioms seeded_traceCyl
#print axioms keySeedDom_subset_transcript
#print axioms keySeed_cyl_of_transcript
end
end Alias29.U2752.LogCap.Price.FreshStageStops
