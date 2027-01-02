import SignLogCapMomentBootBank2752
import SignLogA5PaidReturnTrace2752
import SignLogCapMomentKeyRead2752

/-! Installed scan gaps and class invariance. See InstalledScanGaps2752.md. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Alias29.Images.FieldTree (Node)
open SignerLog (image sub)
open Signer.Scan (atHash reply)
open SignerLog.Scan.TargetStages (Started OwnerStartup startup)
open SignerLog.Scan.TargetStages.Retry.A5 (Paid ScanKept BankFrom)
open SignerLog.Scan.TargetStages.Retry.A5.Payment (paidReturnTrace)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
noncomputable section
open Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3200000

variable {D : Finset Query} (sk : SecretKey) (m : Message) (g : D → BitVec 256)

private abbrev installedCut (k : ℕ) :=
  cutsG sk (topTree sk) m (treeF sk) (markF sk) g k

private def ScanTags (k : ℕ) (qs : List Query) : Prop :=
  ∀ q ∈ qs, q = SaltWire.seed (zM sk m) ∨ unpackWord q.2 0 ≠ 3 ∨
    q = scanQuery sub sk k ((m,g) : Sample D)

private def KeptReady (p : Node × Node) (k j : ℕ) (s : MachineState) : Prop :=
  ∃ fs, ScanKept (tailEntry sk m) (treeK sk ((m,g) : Sample D)) (hashOf ((m,g) : Sample D))
    (Signer.TopTokens.mark p) fs k j s

private def TimedEndpoint (k j T : ℕ) : Prop :=
  (∃ count, (count = j ∨ count = j+1) ∧ runOpen sub sk ((m,g) : Sample D) T ∧
    readyOf sub sk (treeK sk) (markK sk) ((m,g) : Sample D) (k+1) count
      (runState sub sk ((m,g) : Sample D) T) ∧
    BankFrom (treeK sk ((m,g) : Sample D)) (runState sub sk ((m,g) : Sample D) T)) ∨
  ∀ u, T ≤ u → runBlocks sub sk ((m,g) : Sample D) u = runBlocks sub sk ((m,g) : Sample D) T

private theorem runBlocks_eq_at_halt {T u : ℕ}
    (openAt : runOpen sub sk ((m,g) : Sample D) T)
    (halt : Issued.Halt image (runState sub sk ((m,g) : Sample D) T)) (le : T ≤ u) :
    runBlocks sub sk ((m,g) : Sample D) u = runBlocks sub sk ((m,g) : Sample D) T := by
  let x : Sample D := (m,g)
  obtain ⟨fuel,rfl⟩ := Nat.exists_eq_add_of_le le
  have closed : FixedSegment image (hashOf x) (fun _ => False) (runState sub sk x T) 0 1 :=
    .closed (.stop halt.op (by rw [halt.mode]; rfl))
  have zero := Nat.le_zero.mp (closed.sound fuel).1
  unfold runBlocks runAt
  rw [split_compressions_unfinished _ _ T _ fuel openAt]
  change runBlocks sub sk x T +
    (evalWithAnswerFn (hashOf x) (Riscv.execute image fuel (runState sub sk x T))).compressions =
    runBlocks sub sk x T
  rw [zero,Nat.add_zero]

private theorem installed_scan_trace {p : Node × Node} {k j : ℕ} {s : MachineState}
    (picked : evalWithAnswerFn (hashOf ((m,g) : Sample D)) (topTree sk) = some p)
    (boot : BootProof.Returned sk m (hashOf ((m,g) : Sample D)) p (treeK sk ((m,g) : Sample D)))
    (front : OwnerStartup sk m (hashOf ((m,g) : Sample D)))
    (started : Started sk m (hashOf ((m,g) : Sample D))
      (evalWithAnswerFn (hashOf ((m,g) : Sample D)) (startup sk m)))
    (ready : KeptReady sk m g p k j s) :
    ∃ t len qs, 0 < len ∧ Prefix image (hashOf ((m,g) : Sample D)) (fun _ => False) s t len ∧
      TracePrefix (hashOf ((m,g) : Sample D)) (fun _ => False) s t len qs ∧ ScanTags sk m g k qs ∧
      (Cut (KeptReady sk m g p) (k+1) j t ∨ Cut (KeptReady sk m g p) (k+1) (j+1) t ∨
        Issued.Halt image t) := by
  let x : Sample D := (m,g)
  let h := hashOf x
  let q := scanQuery sub sk k x
  obtain ⟨fs,scan,bank⟩ := ready
  obtain ⟨n,_,t,dispatch,_,out⟩ := SignerLog.CapIssue.dispatch_kept_exact ⟨scan,bank⟩
  have call := LogCap.call scan
  have prep := ordinary_prefix (h := h) call.prep
  have tail := ordinary_prefix (h := h) dispatch
  have one : Prefix image h (fun _ => False) (atHash s)
      (writeHash (atHash s) (h (hashInput (atHash s)))) 1 :=
    .hash not_false call.atHash.op call.atHash.mode call.atHash.valid
  have read : TracePrefix h (fun _ => False) (atHash s)
      (writeHash (atHash s) (h (hashInput (atHash s)))) 1 [hashInput (atHash s)] :=
    .hash not_false call.atHash.op call.atHash.mode call.atHash.valid
  have qeq : hashInput (atHash s) = q := call.atHash.input
  rw [qeq] at one read
  have pre := (prep.1.trans one).trans tail.1
  have reads := (prep.2.trans read).trans tail.2
  simp only [List.nil_append,List.append_nil] at reads
  have lift {fs'} {count : ℕ} {u : MachineState} :
      Cut (ScanKept (tailEntry sk m) (treeK sk x) h (Signer.TopTokens.mark p) fs') (k+1) count u →
      Cut (KeptReady sk m g p) (k+1) count u := by
    rintro (bank' | reject)
    · exact .inl ⟨fs',bank'⟩
    · exact .inr reject
  rcases out with ⟨_,skip⟩ | ⟨place,selected,pay⟩
  · refine ⟨t,12+1+n,[q],by omega,pre,reads,?_,.inl (lift skip)⟩
    intro fresh mem
    exact .inr (.inr (List.mem_singleton.mp mem))
  · let payment : Paid :=
      ⟨sk,m,h,p,treeK sk x,fs,k,j,s,t,place,picked,boot,front,started,scan,selected,pay⟩
    obtain ⟨u,⟨len,qs,post,traced,tags⟩,close⟩ := paidReturnTrace payment bank
    refine ⟨u,12+1+n+len,[q]++qs,by omega,pre.trans post,reads.trans traced,?_,.inr ?_⟩
    · intro fresh mem
      rcases List.mem_append.mp mem with first | later
      · exact .inr (.inr (List.mem_singleton.mp first))
      · exact .inr (.inl (tags fresh later))
    · rcases close with ⟨_,cut⟩ | halt
      · exact .inl (lift cut)
      · exact .inr halt

private theorem installed_scan_endpoint {p : Node × Node} {k n j : ℕ}
    (picked : evalWithAnswerFn (hashOf ((m,g) : Sample D)) (topTree sk) = some p)
    (boot : BootProof.Returned sk m (hashOf ((m,g) : Sample D)) p (treeK sk ((m,g) : Sample D)))
    (front : OwnerStartup sk m (hashOf ((m,g) : Sample D)))
    (started : Started sk m (hashOf ((m,g) : Sample D))
      (evalWithAnswerFn (hashOf ((m,g) : Sample D)) (startup sk m)))
    (cut : installedCut sk m g k = some (n,j))
    (bank : BankFrom (treeK sk ((m,g) : Sample D)) (runState sub sk ((m,g) : Sample D) n)) :
    ∃ T qs, n < T ∧ callsG sk m g T = callsG sk m g n ++ qs ∧ ScanTags sk m g k qs ∧
      TimedEndpoint sk m g k j T := by
  let x : Sample D := (m,g)
  let h := hashOf x
  let z := entryOf sub sk x
  have markEq : markK sk x = Signer.TopTokens.mark p := by rw [markK_eq,picked]
  obtain ⟨_,openN,fs,scan⟩ := Cuts.cutAt_spec cut
  change ScanAt z (treeK sk x) h (markK sk x) fs k j (runState sub sk x n) at scan
  rw [markEq] at scan
  obtain ⟨t,len,qs,pos,suffix,trace,tags,out⟩ :=
    installed_scan_trace sk m g picked boot front started ⟨fs,scan,bank⟩
  have safe : SignerLog.HT3Clear.SafeFetch image (fun _ => False) h z n :=
    fun _ _ _ op => ⟨not_false,op⟩
  obtain ⟨before,old⟩ := SignerLog.HT3Clear.transported safe openN
  have all := fixed_of_trace_prefix (before.trans suffix) (old.trans trace)
  have state : runState sub sk x (n+len) = t := all.1
  have openT : runOpen sub sk x (n+len) := all.2.1
  refine ⟨n+len,qs,by omega,all.2.2,tags,?_⟩
  have atCut {count : ℕ} (c : count = j ∨ count = j+1)
      (ready : Cut (KeptReady sk m g p) (k+1) count t) :
      TimedEndpoint sk m g k j (n+len) := by
    rcases ready with ⟨fs,next,kept⟩ | ⟨_,reject⟩
    · refine .inl ⟨count,c,openT,?_,?_⟩
      · change Ready z (treeK sk x) h (markK sk x) (k+1) count (runState sub sk x (n+len))
        rw [state,markEq]
        exact ⟨fs,next⟩
      · rw [state]
        exact kept
    · exact .inr fun u le => runBlocks_eq_at_reject sk x openT (by rw [state]; exact reject) le
  rcases out with skip | paid | halt
  · exact atCut (.inl rfl) skip
  · exact atCut (.inr rfl) paid
  · exact .inr fun u le => runBlocks_eq_at_halt sk m g openT (by rw [state]; exact halt) le

private theorem installed_bank_at_cut {k n j : ℕ} (cut : installedCut sk m g k = some (n,j)) :
    ∃ p : Node × Node,
      evalWithAnswerFn (hashOf ((m,g) : Sample D)) (topTree sk) = some p ∧
      BootProof.Returned sk m (hashOf ((m,g) : Sample D)) p (treeK sk ((m,g) : Sample D)) ∧
      OwnerStartup sk m (hashOf ((m,g) : Sample D)) ∧
      Started sk m (hashOf ((m,g) : Sample D))
        (evalWithAnswerFn (hashOf ((m,g) : Sample D)) (startup sk m)) ∧
      BankFrom (treeK sk ((m,g) : Sample D)) (runState sub sk ((m,g) : Sample D) n) := by
  let x : Sample D := (m,g)
  obtain ⟨n₀,j₀,first,_⟩ := Cuts.cutAt_le cut 0 (Nat.zero_le k)
  obtain ⟨p,picked,boot,front,started,base⟩ := installed_boot_bank sk m g first
  refine ⟨p,picked,boot,front,started,?_⟩
  have all : ∀ k n j, installedCut sk m g k = some (n,j) →
      BankFrom (treeK sk x) (runState sub sk x n) := by
    intro k
    induction k with
    | zero =>
      intro n j hit
      have eq := Prod.mk.inj (Option.some.inj (first.symm.trans hit))
      rw [← eq.1]
      exact base.2
    | succ k ih =>
      intro n j hit
      obtain ⟨before,prior,prev,order⟩ := Cuts.cutAt_pred hit
      obtain ⟨T,qs,after,callsAt,tags,endAt⟩ :=
        installed_scan_endpoint sk m g picked boot front started prev (ih before prior prev)
      rcases endAt with ⟨count,c,openT,ready,bank⟩ | stable
      · by_cases room : T < CYCLE_LIMIT
        · have found := next_cut_eq_of_classified_ready sk (topTree sk) m (treeF sk) (markF sk) g
            prev after room c openT ready callsAt tags
          have eq := Prod.mk.inj (Option.some.inj (found.symm.trans hit))
          rw [← eq.1]
          exact bank
        · obtain ⟨bound,openN,readyN⟩ := Cuts.cutAt_spec hit
          have early := bound.trans_le (Nat.le_of_not_gt room)
          have quiet := (ready_clock sk (treeK sk) (markK sk) openT ready).1
          have reads := (callsG_eq_of_runBlocks_eq sk m g (Nat.le_add_right T 12) quiet).trans callsAt
          exact (no_ready_in_classified_suffix sk (topTree sk) m (treeF sk) (markF sk) g order.le
            (by omega) reads tags openN readyN).elim
      · have no := no_next_cut_of_classified_plateau sk (topTree sk) m (treeF sk) (markF sk) g
          prev callsAt stable tags
        rw [no] at hit
        cases hit
  exact all k n j cut

theorem stepGap_installed : StepGap sk (topTree sk) m (treeF sk) (markF sk) g := by
  intro k
  apply stepAt_of_classified_endpoint sk (topTree sk) m (treeF sk) (markF sk) g
  intro n j cut
  obtain ⟨p,picked,boot,front,started,bank⟩ := installed_bank_at_cut sk m g cut
  obtain ⟨T,qs,after,callsAt,tags,endAt⟩ :=
    installed_scan_endpoint sk m g picked boot front started cut bank
  refine ⟨T,qs,after,callsAt,tags,?_⟩
  rcases endAt with ⟨count,jump,openT,ready,_⟩ | stable
  · refine .inl ⟨openT,?_⟩
    rcases jump with eq | eq
    · exact .inl (by simpa only [eq] using ready)
    · exact .inr (by simpa only [eq] using ready)
  · exact .inr (.inl stable)

theorem entryGap_all_installed : EntryGap sk (topTree sk) m (treeF sk) (markF sk) g := by
  intro n j cut q hq
  have status := status_of_ready sk (treeK sk) (markK sk) cut
  obtain ⟨level,live⟩ := Option.ne_none_iff_exists'.mp status
  exact entryGap_installed sk m 0 level g live n j cut q hq

theorem hunread_installed {k : ℕ} {j : Level}
    (hl : liveAt sub sk (treeK sk) (markK sk) k ((m,g) : Sample D) = some j) :
    scanQuery sub sk k ((m,g) : Sample D) ∉
      callsG sk m g (cutT sk (topTree sk) m (treeF sk) (markF sk) k g) :=
  hunread_of_gaps sk (topTree sk) m (treeF sk) (markF sk) g
    (entryGap_all_installed sk m g) (stepGap_installed sk m g) hl

theorem cut_hinv_installed
    (hD : ∀ (i : ℕ) (g : D → BitVec 256), scanQuery sub sk i ((m,g) : Sample D) ∈ D)
    (i : ℕ) (j : Level) (g₀ : D → BitVec 256)
    (live : liveAt sub sk (treeK sk) (markK sk) i ((m,g₀) : Sample D) = some j)
    (a : BitVec 256) :
    let c := kap sk (topTree sk) m (treeF sk) (markF sk) i g₀
    kap sk (topTree sk) m (treeF sk) (markF sk) i g = c ↔
      kap sk (topTree sk) m (treeF sk) (markF sk) i
        (Function.update g (q0C sk (topTree sk) m (treeF sk) (markF sk) hD i c) a) = c := by
  intro c
  exact cut_hinv (hD := hD) i j (fun g' hl => hunread_installed sk m g' hl)
    (hkey_of_tree sk (Top.root_scanFull_tree sk) m i) c ⟨g₀,rfl,live⟩ g a

#print axioms stepGap_installed
#print axioms entryGap_all_installed
#print axioms hunread_installed
#print axioms cut_hinv_installed
end
end Alias29.U2752.LogCap.Price
