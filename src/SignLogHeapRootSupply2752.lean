import SignLogHeapSearchOffer2752
import SignLogHeapStartSeek2752
import SignLogOfferStart2752

/-!
The offer loop started at the root seek of the empty heap (`SignLogHeapSearchOffer2752`'s `Ready`),
ending in `Offers.ResultAt`.

* `potential_zero`: `potential l H₀ = pot0 l` in closed form: `320 F + 4 Σ cap(2j)² +
  7 Σ tri(cap j) + 1280 (cap 2 + cap 3)` at the empty heap (no records, STEP and CUR zero, no
  bucket entries), evaluated per layer.
* `root_start`: from the stage entry at `resumePC l` with `Environment` and pad zero, the ten port
  steps and the install run reach `AtSeek l (inputsOf l s) H₀ t` with a span of no blocks and at
  most `40 + rootSetup l` cycles, `Preserved s t`, `Environment l t`, pad zero and the full credit.
  It is `begin_search` stopped at the root seek, before the descent to the first tip.
* `Fits l`: `pot0 l + 62 (credit l + 1) + 12·320 + 2627 + 40 + rootSetup l ≤ work l`.
* `result_root`: `FramedRuns l (inputsOf l s) h → Fits l → ResultAt h p l s`.

Hypotheses of `result_root`: `FramedRuns` (the run form of the per-step frame, see
`SignLogHeapSearchOffer2752`) and `Fits l`. `fits_ht0` and `fits_ht1` prove `Fits` for the first two
layers by evaluation; `fits_all` in `SignLogHeapResultAll2752` proves it for every layer from the
repriced `work` (`initial_search_room`).
-/

namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w count addr base addr_nat seekPC length resumePC low)
open Signer.Scan.Attached.Route.LowerCall (Environment Preserved Safe slots)
open Uniform2752.Digest (Place)
open SignerLog.Scan.Offers (Span pad ResultAt FramedResultAt supply_with_permissions
  offerCalls credit totalRecords work)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

variable {l : Layer} {s : MachineState} {h : Hash} {p : Place}

theorem free_zero : freeSlots l H₀ = ∑ j ∈ Finset.Ico 2 (count l), capacity l j := by
  unfold freeSlots
  apply Finset.sum_congr rfl
  intro j _
  rfl

theorem Q_zero : Qpot l H₀ =
    4 * ∑ j ∈ Finset.Ico 2 (count l / 2), capacity l (2 * j) * capacity l (2 * j) := by
  unfold Qpot
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold cellQ cIdx past
  rw [show (H₀.frame j).step = 0 from rfl,show (H₀.frame j).cur = 0 from rfl]
  simp

theorem T_zero : allowT l H₀ (Finset.Ico 4 (count l)) =
    ∑ j ∈ Finset.Ico 4 (count l), 7 * tri (capacity l j) := by
  unfold allowT
  apply Finset.sum_congr rfl
  intro j _
  unfold frameT
  rw [show (H₀.frame j).recs.length = 0 from rfl,show tri 0 = 0 from rfl,Nat.sub_zero]

theorem childAllow_zero (j : ℕ) : childAllow H₀ j = 0 := by
  unfold childAllow
  apply Finset.sum_eq_zero
  intro b _
  rfl

theorem D_zero : allowD l H₀ = 1280 * (capacity l 2 + capacity l 3) := by
  unfold allowD
  rw [childAllow_zero,childAllow_zero]
  rfl

/-- The potential of the empty heap. -/
def pot0 (l : Layer) : ℕ := choose l 316592224 305874252 316740364

theorem potential_zero : potential l H₀ = pot0 l := by
  unfold potential
  rw [free_zero,Q_zero,T_zero,D_zero]
  cases l <;> decide +kernel

theorem free_total : freeSlots l H₀ = totalRecords l := by
  rw [free_zero]
  cases l <;> decide +kernel

/-- Cycles of the install run. -/
def rootSetup (l : Layer) : ℕ := 403 + 74 * length l

theorem root_start (h : Hash) (pc : s.pc = resumePC l) (env : Environment l s)
    (zero : pad s = 0) (allowed : Query → Prop := fun _ => True) :
    ∃ t, Span h l s t 0 (40 + rootSetup l) (0 + (40 + rootSetup l)) allowed ∧ LogHeap.Ready l s t ∧
      AtSeek l (inputsOf l s) H₀ t ∧ Preserved s t ∧ Environment l t ∧ pad t = 0 ∧
      slots t = credit l := by
  obtain ⟨v,pre,calls,port⟩ := SignerLog.Scan.PathWindow.ports_prefix (l := l) h pc
  obtain ⟨d,lead⟩ := SignerLog.Scan.Offers.recover pre calls
  have bound := SignerLog.Scan.Offers.max_cycles lead
  have one : ∀ v : MachineState, (LowerFrames.start l).toNat ≤ v.pc.toNat →
      v.pc.toNat < (LowerFrames.start l).toNat + 4 * (LogHeap.words l).length →
      ¬ SignerLog.Scan.TargetStages.stop l v := by
    intro v lo hi
    rw [LogHeap.code_length] at hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have free : ∀ v : MachineState, 0x3be8 ≤ v.pc.toNat → v.pc.toNat < 0x3c18 →
      ¬ SignerLog.Scan.TargetStages.stop l v := by
    intro v lo hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  obtain ⟨r,k,c,run,q,kc,cc,exit⟩ :=
    LogHeap.install (LogHeap.installed l) LogHeads.clearSite port.pc one free
  obtain ⟨a,b⟩ := q.sound h
  have ready := LogHeap.prepare port exit
  have at0 : AtSeek l (inputsOf l s) H₀ r :=
    ⟨start_real ready env.state (source_of l s),exit.pc,⟨le_rfl,count_one l⟩,by rw [exit.root]; rfl⟩
  have frame : Preserved s r := by
    intro x hx
    apply ready.mem
    · rintro rfl
      exact absurd hx (by unfold Safe; decide)
    · rintro rfl
      exact absurd hx (by unfold Safe; decide)
    · unfold LogHeap.Outside
      have start : 0x80000 ≤ base 1 := by decide
      have finish : base (length l+1) ≤ 0xff6000 := by cases l <;> decide
      unfold Safe at hx
      omega
  have saved := ready.mem 0xb2000 (by decide) (by decide) (.inr (by cases l <;> decide))
  refine ⟨r,⟨?_,_,[],pre.trans a,calls.trans b,by unfold rootSetup; omega,fun _ mem => by cases mem⟩,ready,at0,frame,
    ⟨ready.state.trans env.state,saved.trans env.link,frame.counts env.tab⟩,?_,?_⟩
  · exact (FixedSegment.steps (lead.trans run)
      (FixedSegment.next (post := fun w => w = r) rfl)).weaken le_rfl (by unfold rootSetup; omega)
  · unfold pad
    rw [ready.mem _ (by decide) (by decide) (.inl (by decide))]
    exact zero
  · change (extractWord32 (r.getMem 0xb2010) 0).toNat = _
    rw [ready.count,low,(WordMem.extractWord32_replaceWord32_same _ _).1]
    cases l <;> rfl

/-- The cycle budget of the root start covers the loop's first charge. -/
def Fits (l : Layer) : Prop :=
  pot0 l + 62 * (credit l + 1) + (12 * 320 + 2627) + (40 + rootSetup l) ≤ work l

theorem fits_ht0 : Fits .ht0 := by unfold Fits; decide +kernel
theorem fits_ht1 : Fits .ht1 := by unfold Fits; decide +kernel
theorem fits_ht2 : Fits .ht2 := by unfold Fits; decide +kernel

theorem result_root_with_permissions {allowed : Query → Prop}
    (fr : FramedRuns l (inputsOf l s) h allowed) (fits : Fits l)
    (offer_allowed : ∀ u, ∀ q ∈ offerCalls l u, allowed q)
    (pc : s.pc = resumePC l) (env : Environment l s) (zero : pad s = 0) :
    FramedResultAt h p l s allowed := by
  obtain ⟨t,span,ready,at0,frame,envt,padt,sl⟩ := root_start h pc env zero allowed
  obtain ⟨pos,_,_,_⟩ := SignerLog.Scan.Offers.ceilings l
  have tree : t.getMem 0xb2008 = (inputsOf l s).tree :=
    ready.mem 0xb2008 (by decide) (by decide) (.inr (by cases l <;> decide))
  have init : Ready l (inputsOf l s) t (2 * totalRecords l) (work l - (40 + rootSetup l)) := by
    refine ⟨H₀,at0,shape_zero l,links_zero l,rfl,tree,by rw [sl]; exact pos,
      le_of_eq (by rw [free_total]),?_⟩
    rw [potential_zero,sl]
    unfold Fits at fits
    omega
  unfold Fits at fits
  exact supply_with_permissions (offerSearch (p := p) fr) span offer_allowed frame envt sl padt init
    (by omega) (by omega)

theorem result_root_with_frame (fr : FramedRuns l (inputsOf l s) h) (fits : Fits l)
    (pc : s.pc = resumePC l) (env : Environment l s) (zero : pad s = 0) : FramedResultAt h p l s :=
  result_root_with_permissions fr fits (fun _ _ _ => trivial) pc env zero

theorem result_root (fr : FramedRuns l (inputsOf l s) h) (fits : Fits l)
    (pc : s.pc = resumePC l) (env : Environment l s) (zero : pad s = 0) : ResultAt h p l s :=
  (result_root_with_frame (p := p) fr fits pc env zero).toResultAt

#print axioms result_root_with_frame
#print axioms result_root_with_permissions
#print axioms fits_ht2

end Alias29.U2752.LogHeap.Logical.Traverse
