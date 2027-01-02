import SignLogPrefix2752

namespace Uniform2752.GiveUp.Phys.LogPrefix
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf nonce_index Loaded)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint seed message index stream msg

section
variable {Out : Type} {s : MachineState} {m : Message} {D : Finset Query}
  {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

private theorem skipped_frame {N n : ℕ} [NeZero N] (fs : History Digest.Place)
    (locked : Set D) (x : RetryPrefix.Env D N) (a : BitVec 256) (w : D → BitVec 256) :
    skipped (Refresh.frame (jobPhys mark visit) s n fs locked x (a, w)) =
      if selectPhys mark fs a = none then 1 else 0 := by
  simp only [Refresh.frame, Refresh.attempt, Refresh.current, jobPhys]
  cases e : selectPhys mark fs a with
  | none => simp [skipped]
  | some p =>
    try simp only []
    split <;> simp [skipped]

theorem skip_frame {n : ℕ} (fs : History Digest.Place) (hj : fs.length < 26)
    (locked : Set D) (x : RetryPrefix.Env D (2^25)) :
    (𝔼 o : Refresh.Fresh D, (skipped (Refresh.frame (jobPhys mark visit) s n fs locked x o) : ℝ))
      ≤ ((1 - 1/120000 : ℚ) : ℝ) := by
  have hs : pr (fun a => selectPhys mark fs a = none) ≤
      ((1 - Digest.acceptance + fs.length * Digest.lastMax : ℚ) : ℝ) := by
    refine le_trans ?_ (PhysSelect.skip_le mark fs)
    apply pr_mono
    intro a h
    unfold selectPhys at h
    unfold PhysSelect.kind
    cases ha : Digest.pick mark a with
    | none => rfl
    | some p =>
      by_cases ex : PhysSelect.excluded fs p
      · simp [PhysSelect.kindOf, ex]
      · simp [ha, Option.filter, ex] at h
  have hlo := Digest.floors.1.trans (Digest.floors.2.1.trans (Digest.floor_le hj))
  have hcap : 1 - Digest.acceptance + fs.length * Digest.lastMax ≤ 1 - 1/120000 := by
    refine le_trans (le_of_eq ?_) (sub_le_sub_left hlo 1)
    unfold Digest.floor
    ring
  refine le_trans (le_of_eq ?_) (hs.trans (Rat.cast_le.mpr hcap))
  rw [← Finset.univ_product_univ, Finset.expect_product]
  unfold pr
  refine Finset.expect_congr rfl fun a _ => ?_
  simp only [skipped_frame, Fintype.expect_const]
  by_cases ha : selectPhys mark fs a = none <;> simp [ha]
end

variable {Out : Type} {s : MachineState} {m : Message} {D : Finset Query}
  {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
  {lost : OracleComp HashSpec Bool}

def FrameRate (s : MachineState) (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    (lost : OracleComp HashSpec Bool) (base : Set D) (foot : Digest.Place → Stage → Set D) : Prop :=
  ∀ n k fs (x : RetryPrefix.Env D (2^25)),
    ReadyPhys s mark visit (fun z => evalWithAnswerFn (extend D ∅ z.1) lost = false)
      (n+1) (k+1) fs x →
    (𝔼 o : Refresh.Fresh D, retried (Refresh.frame (jobPhys mark visit) s n fs
      (lockedRun s base foot fs) x o)) ≤ FreshRetry.ceiling 0

theorem rates (R : TableReach (D := D) s visit) (loaded : Loaded s m)
    (reads : ∀ h, evalWithAnswerFn h lost = false → Loop.VisitReads (jobPhys mark visit) s (2^25) h)
    (inBase : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      ∀ hq : q ∈ D, (⟨q,hq⟩ : D) ∈ R.base)
    (rate : FrameRate s mark visit lost R.base R.foot) :
    (access s mark visit lost R.base R.foot).Rates
      (RetryPrefix.attempt (jobPhys mark visit) m s D (2^25)) (2^25) 26 (1 - 1/120000) (1/10^10) := by
  let keep := SelectorReads.keep (jobPhys mark visit) R
  have safe (fs : History Digest.Place) : ∀ a, lockedRun s R.base R.foot fs ⊆ keep fs a :=
    fun _ _ hd => Set.mem_union_left _ hd
  refine RetryPrefix.Access.resample (Ω := Refresh.Fresh D)
    (fun n _ fs x o => Refresh.refresh (keep fs) n x o)
    (fun n _ k _ fs G => Refresh.refreshMean (keep fs) n G)
    (fun n _ k _ fs x _ o => Refresh.refreshFree (safe fs) n x o) ?_
  intro n hn k _ fs x hr
  have ready : ReadyPhys s mark visit
      (fun z => evalWithAnswerFn (extend D ∅ z.1) lost = false) (n+1) (k+1) fs x := hr
  let L := lockedRun s R.base R.foot fs
  have eq (o : Refresh.Fresh D) :
      RetryPrefix.attempt (jobPhys mark visit) m s D (2^25) n k fs (Refresh.refresh (keep fs) n x o) =
        Refresh.frame (jobPhys mark visit) s n fs L x o := by
    let z := Refresh.refresh (fun _ => L) n x o
    have same : Refresh.Free L (n+1) x z := Refresh.refreshFree (fun _ => Set.Subset.rfl) n x o
    have e : evalWithAnswerFn (extend D ∅ x.1) lost = evalWithAnswerFn (extend D ∅ z.1) lost :=
      eval_on_footprint lost (fun q hq =>
        (same.extend_eq (fun hq' => Set.mem_union_left _ (Set.mem_union_left _
          (inBase q hq hq')))).symm)
    exact SelectorReads.refresh_eq (jobPhys mark visit) R o loaded hn
      (SelectorReads.prefixReads_of_visit _ hn (reads _ (e.symm.trans ready.2.2)) _)
  constructor
  · refine le_trans (le_of_eq ?_) (skip_frame (s := s) (mark := mark) (visit := visit)
      (n := n) fs (ready_length s mark visit _ ready) L x)
    exact Finset.expect_congr rfl fun o _ => by rw [eq o]
  · have bound : FreshRetry.ceiling 0 ≤ 1/10^10 :=
      (FreshRetry.ceiling_retry (j := 0) (by decide)).trans (by norm_num)
    refine le_trans (le_of_eq ?_) (Rat.cast_le.mpr ((rate n k fs x ready).trans bound))
    rw [← FreshRetry.frame_mean]
    exact Finset.expect_congr rfl fun o _ => by rw [eq o]

end
end Uniform2752.GiveUp.Phys.LogPrefix
