import SignLogCapMomentSharedCyl2752

/-! The hard block cap at the actual first stop of a reached shared HT stage.
See docs/reduction/SharedReplayHTCap2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (image sub)
open Uniform2752.Digest (Mark)
open Uniform2752.SignSheet15 (hardPrice)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

private theorem shared_ht_segment {z tree v : MachineState} {h : Hash} {mk : Mark}
    {i j k : ℕ} (positive : 0 < k) (small : k < 3)
    (supply : ∀ l, CountedSupply z tree h mk i j l)
    (start : StageEnd z tree h mk i j (layerOfNat k) v) :
    ∃ o, FixedSegment image h
      (fun u => StageEnd z tree h mk i j (layerOfNat (k - 1)) u ∨
        Cut (Ready z tree h mk) (i + 1) (j + 1) u) v
      (hardBlocksHT ⟨k - 1, by omega⟩) o := by
  interval_cases k
  · exact ⟨_, (req_row (supply .ht0) start).weaken (by decide) le_rfl⟩
  · exact ⟨_, (req_row (supply .ht1) start).weaken (by decide) le_rfl⟩

variable {D : Finset Query} (sk : SecretKey) {α : Type} (top : OracleComp HashSpec α)
    (m : Message) (i : ℕ) (r0 : (D → BitVec 256) → Prop)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (j : Level) (s : Fin 3)

/-- The installed HT row caps bound the blocks through the actual first stop. -/
theorem shared_ht_block_cap {g : D → BitVec 256} {n : ℕ} (hn : n < s.val)
    (live : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i (m, g) = some j) :
    let run := runC sk top m i r0
    let e0 := e0C sk top m i tree0 mark0 s
    let Next := sharedNext sk m i tree0 mark0 j s
    let stop := StopC sk m i tree0 mark0 j Next
    let e := Chain.stageEnd run e0 stop
    (∀ l, l < n → PassC sk m i tree0 mark0 j Next l (e (l + 1) g) (run g (e (l + 1) g))) →
      runBlocks sub sk (m, g) (e (n + 1) g) - runBlocks sub sk (m, g) (e n g) ≤
        hardBlocksHT ⟨s.val - n - 1, by have := s.isLt; omega⟩ := by
  intro run e0 Next stop e earlier
  let x : Sample D := (m, g)
  let tree := keyedView tree0 top
  let mark := keyedView mark0 top
  let t := e n g
  have start : stop n t (run g t) ∨
      (runOpen sub sk x t ∧
        StageEnd (entryOf sub sk x) (tree x) (hashOf x) (mark x) i j.val
          (layerOfNat (s.val - n)) (runState sub sk x t)) := by
    cases n with
    | zero =>
      have candidate := shared_prefix_hit sk top m i tree0 mark0 j s live
      have prefix : hitAt sk tree mark s i j.val x t := by
        change hitAt sk tree mark s i j.val x (prefTime sk tree mark s i x)
        unfold prefTime
        rw [live]
        simp only [dif_pos candidate]
        exact (Nat.find_spec candidate).2
      by_cases op : openC t (run g t)
      · rcases (prefix.resolve_right (not_not.mpr op.2)).2 with stage | cut
        · exact Or.inr ⟨op.2, by simpa only [Nat.sub_zero] using stage⟩
        · exact Or.inl (Or.inr (Or.inr ((readyC_iff sk top m i r0 tree0 mark0 j g _).mpr cut)))
      · exact Or.inl (Or.inl op)
    | succ l =>
      have pass := earlier l (Nat.lt_succ_self _)
      have h := (sharedNext_iff_stageEnd sk top m i r0 tree0 mark0 j s
        (g := g) (n := l) (by omega) _).mp pass.2.1
      exact Or.inr ⟨pass.1.2, by simpa only [Nat.sub_sub] using h⟩
  rcases start with immediate | ⟨op, state⟩
  · have exists_ : ∃ r, t ≤ r ∧ stop n r (run g r) := ⟨t, le_rfl, immediate⟩
    have exactTime : e (n + 1) g = t := by
      change Chain.firstAfter run (stop n) t g = t
      unfold Chain.firstAfter
      rw [dif_pos exists_]
      exact le_antisymm (Nat.find_min' exists_ ⟨le_rfl, immediate⟩) (Nat.find_spec exists_).1
    rw [exactTime]
    change runBlocks sub sk x t - runBlocks sub sk x t ≤ _
    simp only [Nat.sub_self, Nat.zero_le]
  · have ksmall : s.val - n < 3 := (Nat.sub_le _ _).trans_lt s.isLt
    obtain ⟨_, segment⟩ := shared_ht_segment (Nat.sub_pos_of_lt hn) ksmall
      (SignerLog.Scan.Offers.lower_supply (entryOf sub sk x) (tree x) (hashOf x) (mark x) i j.val) state
    obtain ⟨k, fee, endpoint⟩ := FixedSegment.reach_after (image := sub.image .sign)
      (h := hashOf x) (z := entryOf sub sk x) (n := t) op segment
    let u := t + k
    have hit : stop n u (run g u) := by
      by_cases op' : openC u (run g u)
      · have last := (endpoint.resolve_right (not_not.mpr op'.2)).2
        rcases last with stage | cut
        · exact Or.inr (Or.inl ((sharedNext_iff_stageEnd sk top m i r0 tree0 mark0 j s hn _).mpr stage))
        · exact Or.inr (Or.inr ((readyC_iff sk top m i r0 tree0 mark0 j g _).mpr (Or.inr cut)))
      · exact Or.inl (Or.inl op')
    have before : e (n + 1) g ≤ u := by
      by_contra h
      exact (Chain.firstAfter_min (run := run) (P := stop n) (Nat.le_add_right t k)
        (Nat.lt_of_not_ge h)) hit
    have mono := runBlocks_mono sub sk x before
    change runBlocks sub sk x u ≤ runBlocks sub sk x t +
      hardBlocksHT ⟨s.val - n - 1, by omega⟩ at fee
    change runBlocks sub sk x (e (n + 1) g) - runBlocks sub sk x t ≤
      hardBlocksHT ⟨s.val - n - 1, by omega⟩
    omega

/-- Convert the installed HT block cap to the dyadic hard price for that stage. -/
theorem shared_ht_hard_price {k cost : ℕ} (positive : 0 < k) (small : k < 3)
    (blocks : cost ≤ hardBlocksHT ⟨k - 1, by omega⟩) :
    blockRate BUDGET_SIGN ^ cost ≤ (hardPrice ⟨k, by omega⟩ : ℝ) := by
  refine (pow_le_pow_right₀ (blockRate_one _) blocks).trans ?_
  interval_cases k
  · exact ht0_hard_pow_le
  · exact ht1_hard_pow_le

#print axioms shared_ht_block_cap
#print axioms shared_ht_hard_price

end
end Alias29.U2752.LogCap.Price
