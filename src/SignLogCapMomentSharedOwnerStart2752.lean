import SignLogCapMomentSharedCyl2752

/-! The exact scheduled Owner start is either a stop or the open HT0 handoff ring.
See docs/reduction/SharedReachedOwnerStage2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (sub)
open Uniform2752.Digest (Mark)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

theorem shared_owner_start_or_stop {D : Finset Query} (sk : SecretKey)
    {α : Type} (top : OracleComp HashSpec α) (m : Message) (i : ℕ)
    (r0 : (D → BitVec 256) → Prop)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (j : Level) (s : Fin 3) (g : D → BitVec 256)
    (live : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i (m, g) = some j) :
    let run := runC sk top m i r0
    let e0 := e0C sk top m i tree0 mark0 s
    let Next := sharedNext sk m i tree0 mark0 j s
    let stop := StopC sk m i tree0 mark0 j Next
    let e := Chain.stageEnd run e0 stop
    (∀ k, k < s.val → PassC sk m i tree0 mark0 j Next k
      (e (k + 1) g) (run g (e (k + 1) g))) →
    stop s.val (e s.val g) (run g (e s.val g)) ∨
      (runOpen sub sk (m, g) (e s.val g) ∧
        StageEnd (entryOf sub sk (m, g))
          (keyedView tree0 top (m, g)) (hashOf ((m, g) : Sample D))
          (keyedView mark0 top (m, g)) i j.val .ht0
          (runState sub sk (m, g) (e s.val g))) := by
  intro run e0 Next stop e earlier
  let x : Sample D := (m, g)
  let tree := keyedView tree0 top
  let mark := keyedView mark0 top
  let t := e s.val g
  by_cases zero : s.val = 0
  · have candidate := shared_prefix_hit sk top m i tree0 mark0 j s live
    have prefix : hitAt sk tree mark s i j.val x t := by
      have t0 : t = e 0 g := by simp only [t, zero]
      rw [t0]
      change hitAt sk tree mark s i j.val x (prefTime sk tree mark s i x)
      unfold prefTime
      rw [live]
      simp only [dif_pos candidate]
      exact (Nat.find_spec candidate).2
    by_cases op : openC t (run g t)
    · rcases (prefix.resolve_right (not_not.mpr op.2)).2 with stage | cut
      · right
        exact ⟨op.2, by simpa [layerOf, zero, layerOfNat] using stage⟩
      · left
        exact Or.inr (Or.inr ((readyC_iff sk top m i r0 tree0 mark0 j g _).mpr cut))
    · left
      exact Or.inl op
  · obtain ⟨k, hk⟩ : ∃ k, s.val = k + 1 := by omega
    have pass := earlier k (by omega)
    have stage := (sharedNext_iff_stageEnd sk top m i r0 tree0 mark0 j s
      (g := g) (n := k) (by omega) _).mp pass.2.1
    right
    refine ⟨pass.1.2, ?_⟩
    have idx : s.val - k - 1 = 0 := by omega
    simpa only [idx, layerOfNat] using stage

#print axioms shared_owner_start_or_stop
end
end Alias29.U2752.LogCap.Price
