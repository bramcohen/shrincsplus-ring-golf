import SignLogExitLink2752
import SignLogCapFailure2752
import SignLogCapInstalled2752
import SignLogIndexedDriver2752
import SignLogIndexedFirst2752
import SignLogCapBootFront2752
import SignLogStoppedLink2752
import SignLogTargetTail2752
import RunOutputFailure
import SignLogCapReturn2752
import SignLogCapFrame2752
import SignLogRetryChain2752
import SignLogCapChoices2752
namespace Alias29.U2752.LogCap
section
open SignerLog.Scan (ExitLink)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog.Scan (Both FailureAt')
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

theorem failure_exact {entry tree s : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {f : Stage}
    (site : FailureAt' s p f)
    (base : s.getReg .x2 = 0x18d0) (live : Active i j) (order : j ≤ i)
    (ix : s.getMem 0x18d0 = BitVec.ofNat 64 (i+1)) (paid : (s.getMem 0x18d8).toNat = j+1)
    (len : fs.length = j) (both : Both fs s) (d : Carry entry tree h mark s) :
    Active (i+1) (j+1) → ∃ u, ExitLink SignerLog.image h s u 50 ∧
      ScanAt entry tree h mark ((p,f)::fs) (i+1) (j+1) u := by
  intro more
  obtain ⟨k,cap,t,run,pc,sp,ok,mem⟩ :=
    SignerLog.Scan.write site base both (by have := live.1; omega)
  have ix' : t.getMem 0x18d0 = BitVec.ofNat 64 (i+1) :=
    (mem _ (fun r => absurd (history_band r) (by decide))).trans ix
  have paid' : (t.getMem 0x18d8).toNat = j+1 := by
    rw [mem _ (fun r => absurd (history_band r) (by decide)),paid]
  have data : Carry entry tree h mark t := d.transfer fun x hx => mem x hx.safe
  have slots := slot_more installed.slots pc sp (by rw [paid']; exact more.1)
  have hi : i+1 ≤ 2^25 := by unfold Active at live; omega
  have resume := resume_steps installed (s := atResume t) rfl sp hi more.1 ix' paid'
  rw [guardPC,if_pos more] at resume
  refine ⟨reenter t,(ExitLink.steps (h := h) ((run.trans slots).trans resume)).weaken (by omega),?_⟩
  exact restored_scan sp ix' paid' more (Nat.succ_le_succ order) (congrArg Nat.succ len) ok data
end
noncomputable section
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Signer.Scan (Paying)
open SignerLog.Scan (ExitLink Succeeds Both FailureAt')
open Uniform2752
open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

def reserve (i j : ℕ) := 471*(2^25-i) + 2839000000*(15-j)

theorem reserve_room : 4416150000 + reserve 0 0 ≤ CYCLE_LIMIT := by
  unfold reserve
  decide +kernel

def Progress (entry tree : MachineState) (h : Hash) (mark : Mark) (fs : History Place)
    (i j : ℕ) (p : Place) (t : MachineState) : Stage ⊕ Unit → Prop
  | .inr _ => Succeeds SignerLog.image h t 2839000000
  | .inl f => Active (i+1) (j+1) → ∃ u, ExitLink SignerLog.image h t u 2839000000 ∧
      ScanAt entry tree h mark ((p,f)::fs) (i+1) (j+1) u

def PaidProgress (entry tree : MachineState) (h : Hash) (mark : Mark) (V : VisitProgram) : Prop :=
  ∀ fs i j s, ScanAt entry tree h mark fs i j s → ∀ p t,
    selectPhys mark fs (answer entry h i) = some p → Paying s t i (answer entry h i) p →
    Progress entry tree h mark fs i j p t
      (evalWithAnswerFn h (V (saltAt entry h i) (answer entry h i) p))

variable {entry tree s t u : MachineState} {h : Hash} {m : Message}
    {mark : Mark} {V : VisitProgram} {n i j : ℕ} {fs : History Place} {p : Place} {f : Stage}

theorem Progress.failure (d : ScanAt entry tree h mark fs i j s)
    (link : ExitLink SignerLog.image h t u 2838999950) (site : FailureAt' u p f)
    (base : u.getReg .x2 = 0x18d0) (ix : u.getMem 0x18d0 = BitVec.ofNat 64 (i+1))
    (paid : (u.getMem 0x18d8).toNat = j+1) (both : Both fs u)
    (carry : Carry entry tree h mark u) : Progress entry tree h mark fs i j p t (.inl f) := by
  intro more
  obtain ⟨v,exit,ready⟩ :=
    failure_exact site base d.live d.order ix paid d.length both carry more
  exact ⟨v,link.trans exit,ready⟩

theorem issue_fuel (loaded : Loop.Loaded entry m) (paid : PaidProgress entry tree h mark V)
    (d : ScanAt entry tree h mark fs i j s) (ok : Issues entry h m mark V n i j fs) :
    Succeeds SignerLog.image h s (reserve i j) := by
  induction n generalizing i j fs s with
  | zero =>
    have act : SignLogCapPotential.Active i j := d.live
    unfold Issues at ok
    rw [SignLogCapPotential.runCap,if_pos act] at ok
    contradiction
  | succ n ih =>
    have tail := ok.next loaded
    have live := d.live
    unfold Active at live
    have edge : Edge entry tree h mark fs i j s (answer entry h i) := d.edge
    rcases edge with ⟨miss,skip⟩|⟨p,t,hit,link,pay⟩
    · rw [miss] at tail
      change Issues entry h m mark V n (i+1) j fs at tail
      obtain ⟨v,run,ready⟩ := skip tail.active
      exact run.success (ih ready tail) (by unfold reserve; omega)
    · have path := paid fs i j s d p t hit pay
      rw [hit] at tail
      dsimp only at tail
      cases ev : evalWithAnswerFn h (V (saltAt entry h i) (answer entry h i) p) with
      | inl f =>
        rw [ev] at tail path
        change Issues entry h m mark V n (i+1) (j+1) ((p,f)::fs) at tail
        obtain ⟨v,run,ready⟩ := path tail.active
        exact (link.trans run).success (ih ready tail) (by unfold reserve; omega)
      | inr b =>
        rw [ev] at path
        change Succeeds SignerLog.image h t 2839000000 at path
        exact link.success path (by unfold reserve; omega)
end
noncomputable section
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open SignerLog (image sub)
open SignerLog.Scan (ExitLink Succeeds stopped_link)
open SignerLog.Scan.TargetStages (tailLoaded visit startup)
open Uniform2752.GiveUp.Phys.LogCapPrefix (capDriver gaveUpCap gaveUpCap_iff_stopped)
open Uniform2752.GiveUp.Phys (jobPhys)
open Uniform2752.Digest (Mark)
open SignLogCapPotential (stopped runCap)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def IndexedFront (sk : SecretKey) (m : Message) (tree : MachineState) (h : Hash)
    (mark : Mark) : Prop :=
  ∃ s, ExitLink image h (tailEntry sk m) s 4416150000 ∧
    ScanAt (tailEntry sk m) tree h mark [] 0 0 s

variable {sk : SecretKey} {m : Message} {tree : MachineState} {h : Hash} {mark : Mark}

theorem IndexedFront.of_ready
    (d : Ready (tailEntry sk m) tree h mark 0 0 (evalWithAnswerFn h (startup sk m)))
    (cost : frontSteps sk m h ≤ 4416150000) : IndexedFront sk m tree h mark := by
  obtain ⟨fs,scan⟩ := d
  have empty : fs = [] := List.length_eq_zero_iff.mp scan.length
  subst fs
  refine ⟨_,?_,scan⟩
  have link := stopped_link image h scanStop CYCLE_LIMIT (tailEntry sk m)
  rw [startup,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  exact link.weaken cost

theorem IndexedFront.of_boot
    (pc : bootStop (bootRun sk m h).1) (state : (bootRun sk m h).1.getReg .x2 = 0x18d0)
    (ix : (bootRun sk m h).1.getMem 0x18d0 = 0) (paid : (bootRun sk m h).1.getMem 0x18d8 = 0)
    (both : SignerLog.Scan.Both [] (bootRun sk m h).1)
    (d : Carry (tailEntry sk m) tree h mark (bootRun sk m h).1)
    (cost : (bootRun sk m h).2.steps + 33 ≤ 4416150000) :
    IndexedFront sk m tree h mark := by
  obtain ⟨fs,scan⟩ := boot_ready state ix paid both d
  have empty : fs = [] := List.length_eq_zero_iff.mp scan.length
  subst fs
  have link := stopped_link image h bootStop CYCLE_LIMIT (tailEntry sk m)
  exact ⟨_,(link.trans (ExitLink.steps (boot_steps pc state ix paid))).weaken cost,scan⟩

theorem IndexedFront.stops (front : IndexedFront sk m tree h mark)
    (paid : PaidProgress (tailEntry sk m) tree h mark (visit sk m))
    (miss : (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none) :
    stopped (capDriver (jobPhys mark (visit sk m)) m (tailEntry sk m)) 0 0 [] h = 1 := by
  obtain ⟨s,link,d⟩ := front
  unfold stopped
  split
  · rfl
  next no =>
    have ok : Issues (tailEntry sk m) h m mark (visit sk m)
        (SignLogCapPotential.N - 0) 0 0 [] := Bool.eq_false_iff.mpr no
    have done := issue_fuel (tailLoaded sk m) paid d ok
    have actual : Succeeds image h (tailEntry sk m) CYCLE_LIMIT := link.success done reserve_room
    exact ((sub.run_output_eq_none_iff h .sign (sk,m)).mp miss (actual CYCLE_LIMIT le_rfl)).elim

theorem IndexedFront.gives_up (front : IndexedFront sk m tree h mark)
    (paid : PaidProgress (tailEntry sk m) tree h mark (visit sk m))
    (miss : (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none) :
    gaveUpCap (jobPhys mark (visit sk m)) m (tailEntry sk m) h = true :=
  (gaveUpCap_iff_stopped _ _ _ _).mpr (front.stops paid miss)
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog (image)
open SignerLog.Scan (ExitLink SavedFor RetryFrame failurePC packed_pos Both)
open SignerLog.Scan.TargetStages.Retry (Agreement Ends runPrefix)
open Signer.Scan.Attached.Route (Request)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Uniform2752.SignRows (Stages)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {entry tree old decoded t w u : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j a b : ℕ} {p : Place} {f : Stage} {T : Stages ℕ Unit}

theorem reached_end (agree : Agreement h w T p b) (bad : T.outcome h p = .inl f) :
    Ends h w b f := by
  unfold Stages.outcome at bad
  split at bad
  next h3 =>
    split at bad
    next h2 =>
      split at bad
      next h1 =>
        split at bad
        · contradiction
        next h0 => cases bad; exact agree.owner h3 h2 h1 h0
      next h1 => cases bad; exact agree.first h3 h2 h1
    next h2 => cases bad; exact agree.second h3 h2
  next h3 => cases bad; exact agree.third h3

theorem saved_stage (req : Request extra old decoded p i j .ht2 w)
    (fr : RetryFrame w u) (stage : Stage) : SavedFor u p stage := by
  have word := req.fields 4320 (.inl (by decide))
  have packed : (u.getMem 4320).toNat = SignerLog.Keys.pos p := by
    rw [fr.mem _ (.inr (.inr (by decide))),word,packed_pos req.coords]
  cases stage <;> simp only [SavedFor]
  · exact packed
  · exact packed
  · exact ⟨(fr.mem 0x1918 (.inr (.inr (by decide)))).trans req.pair,
      (fr.mem 0x1920 (.inr (.inr (by decide)))).trans req.bit⟩
  · exact (fr.mem 0x1910 (.inr (.inr (by decide)))).trans req.row

theorem retry_progress (scan : ScanAt entry tree h mark fs i j old)
    (req : Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 w)
    (start : ExitLink image h t w a) (agree : Agreement h w T p b)
    (bad : T.outcome h p = .inl f) (tab : HasCounts (runPrefix h w f).1)
    (room : a+b+5 ≤ 2839000000) : Progress entry tree h mark fs i j p t (.inl f) := by
  obtain ⟨cost,pc,fr,path⟩ := reached_end agree bad
  have live := scan.live
  unfold Active at live
  have link := SignerLog.Scan.TargetStages.Retry.link h w f
  refine Progress.failure scan ((start.trans link).weaken (by omega))
    ⟨pc,saved_stage req fr f⟩ fr.stack ?_ ?_ ?_ ?_
  · have ix := req.index (by omega)
    rw [show 2^25 - (2^25-(i+1)) = i+1 by omega] at ix
    exact (fr.mem 0x18d0 (.inr (.inr (by decide)))).trans ix
  · rw [fr.mem _ (.inr (.inr (by decide)))]
    have count := req.paid
    omega
  · apply scan.both.frame
    intro x hx
    refine (fr.mem x (.inr (.inl (.inl hx)))).trans ?_
    rcases hx with row|pair|log
    · exact req.keep x (.inr (.inl row))
    · exact req.keep x (.inr (.inr pair))
    · exact req.extra x (.inr log)
  · apply scan.carry.of_counts tab
    rintro x (retry|other)
    · exact (fr.mem x (.inl retry)).trans (req.keep x (.inl retry))
    · refine Eq.trans ?_ (req.extra x (.inl other))
      rcases other with reg|(rfl|rfl)|pack
      · exact path x reg
      · exact fr.mem _ (.inr (.inr (by decide)))
      · exact fr.mem _ (.inr (.inr (by decide)))
      · exact fr.mem _ (.inr (.inl (.inr pack)))
end
noncomputable section
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open SignerLog (image)
open SignerLog.Scan (ExitLink Succeeds)
open SignerLog.Scan.TargetStages (Started Reached visit program)
open SignerLog.Scan.TargetStages.Retry (Agreement runPrefix)
open Signer.Scan (Paying)
open Signer.Scan.Attached.Route (Request)
open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Uniform2752.SignRows (AddressStages Stages)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def ComparedVisit (h : Hash) (w : MachineState) (T : Stages ℕ Unit) (p : Place) (b : ℕ) : Prop :=
  (T.outcome h p = .inr () → Succeeds image h w b) ∧ Agreement h w T p b ∧
  ∀ f, T.outcome h p = .inl f → HasCounts (runPrefix h w f).1

def SelectedPaths (entry tree v : MachineState) (h : Hash) (mark : Mark) : Prop :=
  ∀ fs i j old, ScanAt entry tree h mark fs i j old → ∀ p t,
    selectPhys mark fs (answer entry h i) = some p → Paying old t i (answer entry h i) p →
    let T := (program v).S (saltAt entry h i) (answer entry h i)
    Reached h T p ∧ ∃ decoded w a b, ExitLink image h t w a ∧
      Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 w ∧
      ComparedVisit h w T p b ∧ a+b+5 ≤ 2839000000

theorem SelectedPaths.paid {sk : SecretKey} {m : Message} {tree v : MachineState}
    {h : Hash} {mark : Mark} (paths : SelectedPaths (tailEntry sk m) tree v h mark)
    (front : Started sk m h v) :
    PaidProgress (tailEntry sk m) tree h mark (visit sk m) := by
  intro fs i j old scan p t sel pay
  obtain ⟨clean,decoded,w,a,b,start,req,⟨yes,agree,counts⟩,room⟩ :=
    paths fs i j old scan p t sel pay
  rw [front.visit_eq clean,AddressStages.visit,Stages.compose_eval]
  cases ev : ((program v).S (saltAt (tailEntry sk m) h i)
      (answer (tailEntry sk m) h i)).outcome h p with
  | inl f => exact retry_progress scan req start agree ev (counts f ev) room
  | inr val =>
    cases val
    change Succeeds image h t 2839000000
    exact start.success (yes ev) (by omega)
end
end Alias29.U2752.LogCap
