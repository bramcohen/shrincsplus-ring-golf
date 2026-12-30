import SignLogOwnerChoice2752
import SignLogRetryPrefix2752
import SignLogCapTables2752

/-!
Count tables on every failure prefix of a paid visit (`docs/reduction/SignLogAtRequest2752.md`
§6.1, module 6 of §7).

The count tables `[0x10000, 0x40000)` ride along the stage chain:

* `CReports` is `Reports` with `HasCounts` at the report end, which `Offers.request_steps`
  supplies.
* `CAfter l` is `After l` with `HasCounts` at the next request state. `carry_handoff` moves it
  across the path window's `Handoff`.
* `CCompare` is `Compare` with one more field: when the model stage fails, the machine's stage
  run ends with the tables intact. The miss tail (`stopped_zero`) changes no memory, so
  `miss_counts` takes the tables from the report end.

`failure_counts` puts the stages together into `HasCounts (runPrefix h w f).1` for each
failing stage `f`, mirroring `agreement`. The owner case takes its tables from the failing owner
prefix (§6.1 item 4). `CAfter.owner_counts` reduces it to a counted owner miss from the ring
state, which module 5 supplies.

There are no module-level hypotheses. Every premise is a theorem argument, and each one is the
counted form of a premise that `choice_pair` already takes.
-/

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.KeygenPath (queryTrace)
open Alias29.U2752.Signer.Scan
open Attached (Layer revealSteps advanceCost)
open Attached.Route (Request Report Following Ring)
open Uniform2752.SignRows (AddressStages Stages)
open Uniform2752.Digest (Place)
open Uniform2754.Calls.Digest (Stage)
open Alias29.U2752.LogCap (HasCounts carry_handoff)
open Issue (Prefix Ready Endpoint ownerStop treeRun haltRun)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {h : Hash} {s t w v old decoded : MachineState} {l : Layer}
    {p base chosen : Place} {r : Salt} {a : BitVec 256} {i j b n k target cap : ℕ}

/-- `Reports` with the count tables at the report end. -/
def CReports (h : Hash) (v s : MachineState) (l : Layer) (target : ℕ)
    (p base chosen : Place) (cap : ℕ) : Prop :=
  ∃ t i, Prefix image h (stop l) s t i ∧ Report retryExtra p l s t ∧ HasCounts t ∧
    ((evalWithAnswerFn h (run v l target base)).1.pc = successPC l →
      t.getReg .x10 = 1 ∧
      (∀ q ∈ queryTrace h (run v l target chosen), q ∈ queryTrace h (run v l target base)) ∧
      (∀ u j, Issue.TreePath h l t u j → j ≤ 684 * Attached.Route.depth p l + 682 →
        readTarget u = readTarget (evalWithAnswerFn h (run v l target chosen)).1)) ∧
    ((evalWithAnswerFn h (run v l target base)).1.pc ≠ successPC l →
      t.getReg .x10 = 0) ∧
    i + (684 * Attached.Route.depth p l + 682) ≤ cap

theorem CReports.reports (d : CReports h v s l target p base chosen cap) :
    Reports h v s l target p base chosen cap := by
  obtain ⟨t,i,run,rep,_,pass,fail,cost⟩ := d
  exact ⟨t,i,run,rep,pass,fail,cost⟩

/-- `After` with the count tables at the next request state. -/
def CAfter (h : Hash) (old decoded : MachineState) (p : Place) (n k : ℕ) (l : Layer) :
    Ready := fun target u =>
  readTarget u = target ∧ ∃ v,
    Prefix image h (PathWindow.nextStop l) u v (revealSteps l + advanceCost l) ∧
    LowerFrame u v ∧ Following retryExtra old decoded p n k l v ∧ readTarget v = target ∧
    HasCounts v

theorem CAfter.after (d : CAfter h old decoded p n k l target w) :
    After h old decoded p n k l target w := by
  obtain ⟨e,s,path,fr,next,eq,_⟩ := d
  exact ⟨e,s,path,fr,next,eq⟩

/-- `Compare` plus the count tables at the end of a failing stage run. -/
structure CCompare (h : Hash) (v w : MachineState) (l : Layer) (target : ℕ)
    (base chosen : Place) (next : Ready) (cap : ℕ) : Prop
    extends Compare h v w l target base chosen next cap where
  counts : (evalWithAnswerFn h (run v l target base)).1.pc ≠ successPC l →
    HasCounts (treeRun h w l).1

/-- The miss tail changes no memory, so the stage run ends with the report end's tables. -/
theorem miss_counts (path : Prefix image h (stop l) w t i)
    (rep : Report retryExtra p l s t) (zero : t.getReg .x10 = 0) (tab : HasCounts t)
    (small : i + 4 ≤ CYCLE_LIMIT) : HasCounts (treeRun h w l).1 := by
  have pc : t.pc = (lowerRow l).caller := rep.back.trans (by cases l <;> rfl)
  obtain ⟨u,run,done,_,mem⟩ := (lowerRow l).stopped_zero h t pc zero
  have eq : (lowerRow l).test = stop l := by cases l <;> rfl
  rw [eq] at run
  have miss : u.pc = missPC l := done.trans (by cases l <;> rfl)
  have fin := (path.trans run).finish (Or.inl (Or.inr (Or.inl miss))) small
  have state : (treeRun h w l).1 = u := congrArg Prod.fst fin
  rw [state]
  exact allCounts.preserve tab fun x _ => mem x

theorem compare_counted (req : Request retryExtra old decoded p n k l s)
    (path : Prefix image h (stop l) w t i) (before : LowerFrame w s)
    (rep : Report retryExtra p l s t) (tab : HasCounts t)
    (pass : (evalWithAnswerFn h (run v l target base)).1.pc = successPC l →
      t.getReg .x10 = 1 ∧
      (∀ q ∈ queryTrace h (run v l target chosen), q ∈ queryTrace h (run v l target base)) ∧
      (∀ u j, Issue.TreePath h l t u j → j ≤ 684 * Attached.Route.depth p l + 682 →
        readTarget u = readTarget (evalWithAnswerFn h (run v l target chosen)).1))
    (fail : (evalWithAnswerFn h (run v l target base)).1.pc ≠ successPC l →
      t.getReg .x10 = 0)
    (cost : i + (684 * Attached.Route.depth p l + 682) ≤ b) (small : b ≤ CYCLE_LIMIT) :
    CCompare h v w l target base chosen (CAfter h old decoded p n k l) b where
  toCompare := by
    apply compare_of_paths _ _ small
    · intro hit
      obtain ⟨one,sub,eq⟩ := pass hit
      obtain ⟨u,z,j,pairs,tree,len,out,suffix,hand,next,fr,last⟩ :=
        PathWindow.report_cut h req rep one
      have same := eq u j tree len
      have carry : readTarget z = readTarget u := by
        unfold readTarget
        rw [hand.target,out.target]
      exact ⟨sub,u,i+j,⟨path.trans tree.path,tree.pc⟩,by omega,
        ⟨same,z,suffix,last,next,carry.trans same,carry_handoff hand tab⟩,before.trans fr⟩
    · intro miss
      obtain ⟨u,run,done⟩ := report_miss path before rep (fail miss) (show i+4 ≤ b by omega)
      exact ⟨u,i+4,run,done⟩
  counts miss := miss_counts path rep (fail miss) tab (by omega)

theorem CReports.enter (d : CReports h v s l target p base chosen cap)
    (req : Request retryExtra old decoded p n k l s)
    (path : Prefix image h (stop l) w s j) (fr : LowerFrame w s)
    (room : j + cap ≤ b) (small : b ≤ CYCLE_LIMIT) :
    CCompare h v w l target base chosen (CAfter h old decoded p n k l) b := by
  obtain ⟨t,i,run,rep,tab,pass,fail,cost⟩ := d
  exact compare_counted req (path.trans run) fr rep tab pass fail (by omega) small

theorem CReports.top (d : CReports h v s .ht2 0 p base chosen b)
    (req : Request retryExtra old decoded p n k .ht2 s) (small : b ≤ CYCLE_LIMIT) :
    CCompare h v s .ht2 0 base chosen (CAfter h old decoded p n k .ht2) b :=
  d.enter req Prefix.refl ⟨fun _ _ => rfl,fun _ _ => rfl⟩ (by omega) small

theorem CAfter.ht1 (prev : CAfter h old decoded p n k .ht2 target w)
    (build : ∀ s, Request retryExtra old decoded p n k .ht1 s → readTarget s = target →
      HasCounts s → CReports h v s .ht1 target p base chosen cap)
    (room : revealSteps .ht2 + advanceCost .ht2 + cap ≤ b) (small : b ≤ CYCLE_LIMIT) :
    CCompare h v w .ht1 target base chosen (CAfter h old decoded p n k .ht1) b := by
  obtain ⟨_,s,path,fr,req,eq,tab⟩ := prev
  exact (build s req eq tab).enter req path fr room small

theorem CAfter.ht0 (prev : CAfter h old decoded p n k .ht1 target w)
    (build : ∀ s, Request retryExtra old decoded p n k .ht0 s → readTarget s = target →
      HasCounts s → CReports h v s .ht0 target p base chosen cap)
    (room : revealSteps .ht1 + advanceCost .ht1 + cap ≤ b) (small : b ≤ CYCLE_LIMIT) :
    CCompare h v w .ht0 target base chosen (CAfter h old decoded p n k .ht0) b := by
  obtain ⟨_,s,path,fr,req,eq,tab⟩ := prev
  exact (build s req eq tab).enter req path fr room small

/-- The owner case: a counted owner miss from the ring state gives the tables at the end of
the halting run from the HT0 exit. -/
theorem CAfter.owner_counts (prev : CAfter h old decoded p n k .ht0 target w)
    (build : ∀ s, Ring retryExtra old decoded p n k s → readTarget s = target →
      HasCounts s → (evalWithAnswerFn h (owner v r a p target)).2 = none →
        ∃ u i, Prefix image h ownerStop s u i ∧ Miss s u .owner i cap ∧ HasCounts u)
    (room : revealSteps .ht0 + advanceCost .ht0 + cap ≤ b) (small : b ≤ CYCLE_LIMIT)
    (no : (evalWithAnswerFn h (owner v r a p target)).2 = none) :
    HasCounts (haltRun h w).1 := by
  obtain ⟨_,s,path,_,ring,eq,tab⟩ := prev
  obtain ⟨u,i,run,miss,cu⟩ := build s ring eq tab no
  have bound : revealSteps .ht0 + advanceCost .ht0 + i ≤ CYCLE_LIMIT := by
    have := miss.cost
    omega
  obtain ⟨state,_⟩ := Issue.owner_result (path.trans run) (Or.inl (Or.inl miss.pc)) bound
  rw [state]
  exact cu

theorem CCompare.failed_counts {L : Type} (f : L → Place) (j i : L) (l : Layer) (target : ℕ)
    {next : Ready} (d : CCompare h v w l target (f j) (f i) next b) :
    let result := evalWithAnswerFn h (AddressStages.selectLeaf
      (fromLeaf (fun x => run v l target (f x)) j l) i)
    result.2.1 ≠ true → HasCounts (treeRun h w l).1 := by
  intro result fail
  apply d.counts
  intro pc
  apply fail
  simp only [result,AddressStages.select_eval,fromLeaf,evalWithAnswerFn_bind,
    evalWithAnswerFn_pure,Uniform2752.SignRows.Record.value,decide_eq_true_eq]
  exact pc

/-- The four failing stages of `Stages.outcome`. -/
theorem of_stages {T : Stages ℕ Unit} {P : Stage → Prop}
    (third : (T.r3 h p).2.1 ≠ true → P .third)
    (second : (T.r3 h p).2.1 = true → (T.r2 h p).2.1 ≠ true → P .second)
    (first : (T.r3 h p).2.1 = true → (T.r2 h p).2.1 = true → (T.r1 h p).2.1 ≠ true → P .first)
    (own : (T.r3 h p).2.1 = true → (T.r2 h p).2.1 = true → (T.r1 h p).2.1 = true →
      (T.r0 h p).2 = none → P .owner)
    {f : Stage} (bad : T.outcome h p = Sum.inl f) : P f := by
  unfold Stages.outcome at bad
  split at bad
  next h3 =>
    split at bad
    next h2 =>
      split at bad
      next h1 =>
        split at bad
        · contradiction
        next h0 => cases bad; exact own h3 h2 h1 h0
      next h1 => cases bad; exact first h3 h2 h1
    next h2 => cases bad; exact second h3 h2
  next h3 => cases bad; exact third h3

/-- The count tables on every failure prefix of the paid visit. -/
theorem failure_counts {b3 b2 b1 : ℕ} (middle bottom near : Ready)
    (third : CCompare h v w .ht2 0 (0,0,0,p.2.2.2) (0,0,p.2.2) middle b3)
    (second : ∀ t s, middle t s → CCompare h v s .ht1 t (0,0,p.2.2) (0,p.2) bottom b2)
    (first : ∀ t s, bottom t s → CCompare h v s .ht0 t (0,p.2) p near b1)
    (last : ∀ t s, near t s → (evalWithAnswerFn h (owner v r a p t)).2 = none →
      HasCounts (haltRun h s).1)
    {f : Stage} (bad : ((program v).S r a).outcome h p = .inl f) :
    HasCounts (runPrefix h w f).1 := by
  let T := (program v).S r a
  let x := treeRun h w .ht2
  let y := treeRun h x.1 .ht1
  have top (ok : (T.r3 h p).2.1 = true) : middle (T.r3 h p).2.2 x.1 :=
    (Issue.Pass.transfer (v := v) (h := h) (w := w) (fun c => (0,0,c,p.2.2.2))
      0 p.2.2.1 .ht2 0 third.pass ok).1.1
  have mid (h3 : (T.r3 h p).2.1 = true) (h2 : (T.r2 h p).2.1 = true) :
      bottom (T.r2 h p).2.2 y.1 :=
    (Issue.Pass.transfer (v := v) (h := h) (w := x.1) (fun d => (0,d,p.2.2))
      0 p.2.1 .ht1 (T.r3 h p).2.2 (second _ _ (top h3)).pass h2).1.1
  refine of_stages (T := T) (P := fun f => HasCounts (runPrefix h w f).1) ?_ ?_ ?_ ?_ bad
  · intro no
    exact CCompare.failed_counts (fun c => (0,0,c,p.2.2.2)) 0 p.2.2.1 .ht2 0 third no
  · intro h3 no
    exact CCompare.failed_counts (fun d => (0,d,p.2.2)) 0 p.2.1 .ht1 _ (second _ _ (top h3)) no
  · intro h3 h2 no
    exact CCompare.failed_counts (fun i => (i,p.2)) 0 p.1 .ht0 _ (first _ _ (mid h3 h2)) no
  · intro h3 h2 h1 h0
    have ok := Issue.Pass.transfer (v := v) (h := h) (w := y.1) (fun i => (i,p.2))
      0 p.1 .ht0 (T.r2 h p).2.2 (first _ _ (mid h3 h2)).pass h1
    exact last _ _ ok.1.1 h0

#print axioms CReports.reports
#print axioms CAfter.after
#print axioms miss_counts
#print axioms compare_counted
#print axioms CReports.top
#print axioms CAfter.ht1
#print axioms CAfter.ht0
#print axioms CAfter.owner_counts
#print axioms CCompare.failed_counts
#print axioms of_stages
#print axioms failure_counts

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
