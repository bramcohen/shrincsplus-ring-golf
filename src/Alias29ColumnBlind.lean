import Alias29ColumnTabs
namespace Alias29.TableRun
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open scoped ENNReal
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
theorem runO_snd_le (P : Prm G D) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (s : St G Msg D) (p : St G Msg D × Nat),
      p ∈ support (runO P adv rem srem s) → p.2 ≤ rem := by
  intro adv
  induction adv with
  | done =>
    intro rem srem s p hp
    simp only [runO, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact Nat.zero_le _
  | hq r m k ih =>
    intro rem srem s p hp
    cases rem with
    | zero => simp only [runO, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact le_rfl
    | succ rem =>
      simp only [runO, mem_support_bind_iff] at hp
      obtain ⟨q, -, hp⟩ := hp
      exact (ih q.1 rem srem q.2 p hp).trans (Nat.le_succ _)
  | sign m k ih =>
    intro rem srem s p hp
    cases rem with
    | zero => simp only [runO, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact le_rfl
    | succ rem =>
      cases srem with
      | zero => simp only [runO, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact Nat.zero_le _
      | succ srem =>
        simp only [runO, mem_support_bind_iff] at hp
        obtain ⟨q, -, hp⟩ := hp
        exact (ih q.1 rem srem q.2 p hp).trans (Nat.le_succ _)
  | other k ih =>
    intro rem srem s p hp
    cases rem with
    | zero => simp only [runO, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact le_rfl
    | succ rem =>
      simp only [runO, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨s', -, q, hq, rfl⟩ := hp
      exact Nat.succ_le_succ (ih rem srem s' q hq)

private theorem swap3' {α β γ δ : Type} (A : ProbComp α) (B : ProbComp β) (X : ProbComp γ)
    (f : α → β → γ → ProbComp δ) :
    𝒮[A >>= fun a => B >>= fun b => X >>= fun x => f a b x] =
      𝒮[X >>= fun x => A >>= fun a => B >>= fun b => f a b x] := by
  rw [evalSPMF_bind_congr' A (fun a => evalSPMF_bind_bind_swap B X (f a))]
  exact evalSPMF_bind_bind_swap A X _

private theorem const2' {α β δ : Type} (A : ProbComp α) (B : ProbComp β) (Y : ProbComp δ) :
    𝒮[A >>= fun _ => B >>= fun _ => Y] = 𝒮[Y] := by
  rw [evalSPMF_bind_congr' A (fun _ =>
    ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero B (by simp) Y)]
  exact ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero A (by simp) Y

theorem runO_stream_law (P : Prm G D) {β : Type} :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (c : Core G Msg D) (nb ne : Nat)
      (F : Core G Msg D × Nat → β),
      𝒮[ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist nb >>= fun bR =>
          ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist ne >>= fun eR =>
          runO P adv rem srem ⟨c, bR, eR⟩ >>= fun p => pure (F (p.1.core, p.2))] =
      𝒮[runO P adv rem srem ⟨c, [], []⟩ >>= fun p => pure (F (p.1.core, p.2))] := by
  intro adv
  induction adv with
  | done =>
    intro rem srem c nb ne F
    simp only [runO, pure_bind]; exact const2' _ _ _
  | hq r m k ih =>
    intro rem srem c nb ne F
    cases rem with
    | zero => simp only [runO, pure_bind]; exact const2' _ _ _
    | succ rem =>
      simp only [runO, hqStep, bind_assoc]
      rw [swap3']
      apply evalSPMF_bind_congr'; intro pre
      cases pre with
      | fin a c1 => simp only [pure_bind]; exact ih a rem srem c1 nb ne F
      | early x c1 =>
        simp only [bind_assoc, pure_bind]
        rw [evalSPMF_bind_congr' _ (fun bR => sampleList_pop_law P.dist ne
          (fun p => runO P (k (some p.1)) rem srem ⟨earlyUpd m x p.1 c1, bR, p.2⟩ >>= fun q =>
            pure (F (q.1.core, q.2))))]
        rw [evalSPMF_bind_bind_swap]
        simp only [popOr, bind_assoc, pure_bind]
        apply evalSPMF_bind_congr'; intro g
        exact ih (some g) rem srem (earlyUpd m x g c1) nb (ne - 1) F
  | sign m k ih =>
    intro rem srem c nb ne F
    cases rem with
    | zero => simp only [runO, pure_bind]; exact const2' _ _ _
    | succ rem =>
      cases srem with
      | zero => simp only [runO, pure_bind]; exact const2' _ _ _
      | succ srem =>
        simp only [runO, signStep, bind_assoc]
        rw [swap3']
        apply evalSPMF_bind_congr'; intro pre
        cases pre with
        | fin a c1 => simp only [pure_bind]; exact ih a rem srem c1 nb ne F
        | fresh x c1 =>
          simp only [bind_assoc, pure_bind]
          rw [evalSPMF_bind_congr' _ (fun a => evalSPMF_bind_bind_swap
            (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist ne)
            (popOr P.dist a) (fun eR p =>
              runO P (k (some (x, p.1))) rem srem ⟨freshUpd m x p.1 c1, p.2, eR⟩ >>= fun q =>
                pure (F (q.1.core, q.2))))]
          rw [sampleList_pop_law P.dist nb
            (fun p => ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist ne >>= fun eR =>
              runO P (k (some (x, p.1))) rem srem ⟨freshUpd m x p.1 c1, p.2, eR⟩ >>= fun q =>
                pure (F (q.1.core, q.2)))]
          simp only [popOr, bind_assoc, pure_bind]
          apply evalSPMF_bind_congr'; intro g
          exact ih (some (x, g)) rem srem (freshUpd m x g c1) (nb - 1) ne F
  | other k ih =>
    intro rem srem c nb ne F
    cases rem with
    | zero => simp only [runO, pure_bind]; exact const2' _ _ _
    | succ rem =>
      simp only [runO, otherStep, bind_assoc, pure_bind]
      rw [swap3']
      apply evalSPMF_bind_congr'; intro b
      exact ih rem srem _ nb ne (fun z => F (z.1, z.2 + 1))

def detGameO (P : Prm G D) (adv : Adv G Msg D) (Q L : Nat) : ProbComp (Core G Msg D × Nat) :=
  runO P adv Q L (initSt [] []) >>= fun p => pure (p.1.core, p.2)

theorem detGame_eq_detGameO (P : Prm G D) (adv : Adv G Msg D) (Q L : Nat) :
    detGame P adv Q L = detGameO P adv Q L >>= fun p => pure p.1 := by
  unfold detGame detGameO
  rw [← runO_fst P adv Q L (initSt [] [])]
  simp only [bind_assoc, pure_bind]

theorem detGameO_eq_blind (P : Prm G D) (adv : Adv G Msg D) (Q L N : Nat) :
    𝒮[detGameO P adv Q L] =
      𝒮[ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L >>= fun b =>
          ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N >>= fun e =>
          runO P adv Q L (initSt b e) >>= fun p => pure (p.1.core, p.2)] :=
  (runO_stream_law P adv Q L emptyCore L N (fun z => z)).symm


#print axioms detGameO_eq_blind
end Alias29.TableRun
