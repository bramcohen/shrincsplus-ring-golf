import SignRowsReplay2752
import Uniform2752GateAvg

set_option autoImplicit false
namespace Uniform2752.GiveUp.DirectReplay
open Uniform2752.GiveUp.Phys
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf)
open Uniform2752.SignRows (idx Shares shared_upper Within within_agree within_mono Stages)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
attribute [local irreducible] footprint seed message index stream

variable {D : Finset Query}


theorem not_excluded {mark : Digest.Mark} {fs : History Digest.Place} {a : BitVec 256}
    {p : Digest.Place} (hit : Digest.select mark fs a = some p) (unused : ¬ Digest.used fs p) :
    ¬ Uniform2752.PhysSelect.excluded fs p := by
  have unblocked := ((Digest.select_iff mark fs a p).mp hit).2
  rintro ⟨⟨q,st⟩,hf,e⟩
  cases st with
  | owner =>
    have eq : p = q := e
    exact unused ⟨(q,.owner),hf,congrArg Prod.snd eq⟩
  | first => exact unused ⟨(q,.first),hf,e⟩
  | second => exact unblocked ⟨(q,.second),hf,e⟩
  | third => exact unblocked ⟨(q,.third),hf,e⟩

section
variable {Out : Type} (s : MachineState) (mark : Digest.Mark)
  (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))

/-- A retry on the frame is a selected place stopping at a stage on the frame tape. -/
theorem stopped {n : ℕ} {fs : History Digest.Place} {L : Set D} {x : RetryPrefix.Env D (2^25)}
    {a : BitVec 256} {w : D → BitVec 256}
    (h : retried (Refresh.frame (job mark visit) s n fs L x (a, w)) = 1) :
    ∃ p st, Digest.select mark fs a = some p ∧
      evalWithAnswerFn (frameTape s n L x a w)
        (visit (nonce (baseOf s (extend D ∅ (Refresh.refresh (fun _ => L) n x (a, w)).1)) (2^25) n)
          a p) = Sum.inl st := by
  simp only [Refresh.frame, Refresh.attempt, Refresh.current, job] at h
  cases e : Digest.select mark fs a with
  | none => simp [e, retried] at h
  | some p =>
    simp only [e] at h
    cases ev : evalWithAnswerFn (frameTape s n L x a w)
        (visit (nonce (baseOf s (extend D ∅ (Refresh.refresh (fun _ => L) n x (a, w)).1)) (2^25) n)
          a p) with
    | inl st => exact ⟨p, st, rfl, ev⟩
    | inr o =>
      exfalso
      unfold frameTape at ev
      simp only [Nat.reducePow] at ev
      simp [ev, retried] at h

/-- Each record of an established history stopped there at the table. -/
theorem recorded {r : ℕ} {x : RetryPrefix.Env D (2^25)} :
    ∀ {fs : History Digest.Place}, Established s mark visit r fs x → ∀ f ∈ fs,
      ∃ j : ℕ, r ≤ j ∧ j < 2^25 ∧ evalWithAnswerFn (RetryPrefix.table s x)
        (visit (nonce (baseOf s (extend D ∅ x.1)) (2^25) j)
          (x.2 (Refresh.pos (2^25) j)) f.1) = Sum.inl f.2
  | [], _, f, hf => absurd hf (List.not_mem_nil)
  | g :: older, h, f, hf => by
    obtain ⟨⟨j,lo,hi,_,ev⟩,rest⟩ := h
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨j,lo,hi,ev⟩
    · exact recorded rest f hf
end

section
variable {O Out : Type} {s : MachineState} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
  {S : Salt → BitVec 256 → Stages O Out}

theorem prior {m : Message} {lost : OracleComp HashSpec Bool}
    (R : RunReach (D := D) s visit) (G : Avg2.GateCore s mark visit lost R.base)
    (loaded : Loop.Loaded s m) {n k : ℕ} {fs : History Digest.Place}
    {x : RetryPrefix.Env D (2^25)}
    (ready : ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) k fs x) (a : BitVec 256) (w : D → BitVec 256)
    (f : Digest.Place × Stage) (hf : f ∈ fs) :
    ∃ sa b, evalWithAnswerFn (frameTape s n (lockedRun s R.base R.foot fs) x a w)
      (visit sa b f.1) = Sum.inl f.2 := by
  have len : 2^25 ≤ 2^64 := by decide +kernel
  let L := lockedRun s R.base R.foot fs
  let y := Refresh.refresh (fun _ => L) n x (a,w)
  have free : Refresh.Free L (n+1) x y := Refresh.refreshFree (fun _ => Set.Subset.rfl) n x (a,w)
  obtain ⟨j,lo,hi,ev⟩ := recorded s mark visit ready.2.1 f hf
  let sa := nonce (baseOf s (extend D ∅ x.1)) (2^25) j
  let b := x.2 (Refresh.pos (2^25) j)
  refine ⟨sa,b,Eq.trans ?_ ev⟩
  apply Uniform2752.Asked.eval_on_calls
  intro q hq
  have vis := Refresh.prefix_visible len s n y
  have tab := table_visible (s := s) len j x
  by_cases hm : q ∈ Set.range (message s)
  · obtain ⟨i,hi',e⟩ := Avg2.family_part_core G loaded len hi x ready.2.2
      (p := f.1) hq hm
    have seedEq := free.extend_eq (q := seed s)
      (fun h => mem_lockedRun_seed R.base R.foot fs h rfl)
    have now := vis.salt i (by omega)
    rw [index,seedEq,← index] at now
    rw [e]
    exact now.trans ((free.earlier i (by omega)).trans (tab.salt i hi').symm)
  · change Refresh.prefixHash s n y q = RetryPrefix.table s x q
    rw [vis.outside _ hm,tab.outside _ hm]
    exact free.extend_eq fun h => mem_lockedRun_foot R.base R.foot hf
      (R.outside_fail _ sa b f.1 f.2 q ev hq hm h)

structure Flags (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    (S : Salt → BitVec 256 → Stages O Out) : Prop where
  /-- (I1) the visit is the paid path -/
  compose : ∀ sa a p, visit sa a p = (S sa a).compose p
  /-- (I4), the success flag: on a common tape, the flag of HT stage `k` is fixed by `αₖ` and the
  incoming carry -/
  ok3 : ∀ sa a sa' a' p q, Shares 3 p q → ∀ t : Hash,
    (evalWithAnswerFn t ((S sa a).s3 p)).2.1 = (evalWithAnswerFn t ((S sa' a').s3 q)).2.1
  ok2 : ∀ sa a sa' a' p q, Shares 2 p q → ∀ (t : Hash) o,
    (evalWithAnswerFn t ((S sa a).s2 p o)).2.1 = (evalWithAnswerFn t ((S sa' a').s2 q o)).2.1
  ok1 : ∀ sa a sa' a' p q, Shares 1 p q → ∀ (t : Hash) o,
    (evalWithAnswerFn t ((S sa a).s1 p o)).2.1 = (evalWithAnswerFn t ((S sa' a').s1 q o)).2.1
  /-- (I4), the carry: the carry out of HT stage `k` reads the lower marked leaf, so it is fixed by
  `α_{k-1}` (and the incoming carry), not by `αₖ` -/
  carry3 : ∀ sa a sa' a' p q, Shares 2 p q → ∀ t : Hash,
    (evalWithAnswerFn t ((S sa a).s3 p)).2.2 = (evalWithAnswerFn t ((S sa' a').s3 q)).2.2
  carry2 : ∀ sa a sa' a' p q, Shares 1 p q → ∀ (t : Hash) o,
    (evalWithAnswerFn t ((S sa a).s2 p o)).2.2 = (evalWithAnswerFn t ((S sa' a').s2 q o)).2.2

theorem replayed {m : Message} {lost : OracleComp HashSpec Bool}
    (R : RunReach (D := D) s visit) (G : Avg2.GateCore s mark visit lost R.base)
    (loaded : Loop.Loaded s m) (rf : Flags visit S)
    {n k : ℕ} {fs : History Digest.Place} {x : RetryPrefix.Env D (2^25)}
    (ready : ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) k fs x) {a : BitVec 256} {p : Digest.Place}
    (sel : Digest.select mark fs a = some p) (unused : ¬ Digest.used fs p)
    {i : ℕ} (st : Uniform2752.PhysSelect.stratum fs p = some i) (sa : Salt) (w : D → BitVec 256)
    {stage : Stage}
    (stop : (S sa a).outcome (frameTape s n (lockedRun s R.base R.foot fs) x a w) p =
      Sum.inl stage) : idx stage ≤ i := by
  let g := frameTape s n (lockedRun s R.base R.foot fs) x a w
  obtain ⟨lt, f, hf, le, sh⟩ := shared_upper (not_excluded sel unused) st
  obtain ⟨sa', a', ev⟩ := prior R G loaded ready a w f hf
  rw [rf.compose,Stages.compose_eval] at ev
  obtain ⟨k3,k2,k1⟩ := Stages.passed _ ev
  obtain ⟨f3,f2,f1⟩ := failed stop
  by_contra big
  have stage_cases : idx stage = 3 ∨ idx stage = 2 ∨ idx stage = 1 := by
    cases stage <;> simp [idx] at big ⊢
  rcases stage_cases with h3 | h2 | h1
  · have pass : ((S sa a).r3 g p).2.1 = true :=
      (rf.ok3 sa a sa' a' p f.1 (sh 3 lt) g).trans (k3 (by omega))
    exact Bool.noConfusion (pass.symm.trans (f3 h3))
  · have carry : ((S sa a).r3 g p).2.2 = ((S sa' a').r3 g f.1).2.2 :=
      rf.carry3 sa a sa' a' p f.1 (sh 2 (by omega)) g
    have pass : ((S sa a).r2 g p).2.1 = true := by
      rw [Stages.r2,carry]
      exact (rf.ok2 sa a sa' a' p f.1 (sh 2 (by omega)) g _).trans (k2 (by omega))
    exact Bool.noConfusion (pass.symm.trans (f2 h2).2)
  · have carry : ((S sa a).r3 g p).2.2 = ((S sa' a').r3 g f.1).2.2 :=
      rf.carry3 sa a sa' a' p f.1 (sh 2 (by omega)) g
    have lower : ((S sa a).r2 g p).2.2 = ((S sa' a').r2 g f.1).2.2 := by
      rw [Stages.r2,carry]
      exact rf.carry2 sa a sa' a' p f.1 (sh 1 (by omega)) g _
    have pass : ((S sa a).r1 g p).2.1 = true := by
      rw [Stages.r1,lower]
      exact (rf.ok1 sa a sa' a' p f.1 (sh 1 (by omega)) g _).trans (k1 (by omega))
    exact Bool.noConfusion (pass.symm.trans (f1 h1).2.2)

end
end
end Uniform2752.GiveUp.DirectReplay
