import ReaderSnapshotFrameCarry2752
import ReaderMeasureDescent2752

/-! Tie a successful receipt's paid searches to the three shifted reader selectors. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route (row)
open Alias29.U2752.SignerLog.Scan.TargetStages (readTarget successPC missPC rowIndex)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (treeRun)
open Alias29.U2752.SignerLog.CapIssue (Arrived)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Launch Entry lowerBodyBank)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (RingCut result Chain HandedAt Search input flag search)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Alias29.U2752.LogHeap.Logical.Traverse (treeNumber)
open Uniform2752.Reader.PaidCylinder (paidBase paidBase_covers PaidCell paidHit)
open _root_.Alias29.U2752.Top.Mem.SignerHeap (inputLeaves)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (shift)
open Uniform2752.Reuse.Mask.LogRows
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (addr)
open Uniform2752.CountScreen (newCT)
open Alias29.U2754.Images (RawTable)
open Alias29.Shortage (Ans)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (CoeffAt Scheduled)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (Trial)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3300000

theorem top_record_of_launch_of_direct (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {x : Paid} {d w : MachineState} (launch : Launch x d w)
    (direct : ∀ q, DirectGate.Direct q → x.h q = u.reference (bank a Q) q)
    (tagged : inputLeaves x.h x.sk = scanInput
      (tau (bank a Q) 3 0 (shift a Q seed u.posteriorOrdinary))) :
    ∃ b : Opp 3, rec3 (bank a Q) (paidBase (bank a Q) I)
      (shift a Q seed u.posteriorOrdinary) = some b ∧
      readTarget w = (outCarry 3 (by decide) b x.p.2.2.2).val := by
  let y := shift a Q seed u.posteriorOrdinary
  have agree (j : J_HT3 (domain a Q)) : y j.val = x.h j.val.val :=
    (shift_topCell_eq_reference a Q u seed j).trans (direct _ (topCell_direct j)).symm
  obtain ⟨b,selected,carry⟩ := paidBase_covers (bank a Q) (tau (bank a Q) 3 0 y)
    launch tagged (fun j => y j.val) (fun j _ => agree j)
  exact ⟨b,selected,carry⟩

theorem top_record_of_fitted_launch (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (ref : src.hash = u.reference (bank a Q))
    (fixed : DirectGate.Fixed src.menu)
    {x : Paid} {d w : MachineState} (launch : Launch x d w) (sameHash : x.h = trial.h)
    (tagged : inputLeaves x.h x.sk = scanInput
      (tau (bank a Q) 3 0 (shift a Q seed u.posteriorOrdinary))) :
    ∃ b : Opp 3, rec3 (bank a Q) (paidBase (bank a Q) I)
      (shift a Q seed u.posteriorOrdinary) = some b ∧
      readTarget w = (outCarry 3 (by decide) b x.p.2.2.2).val := by
  obtain ⟨_,_,_,_,_,_,_,r,attached,_,keep⟩ := fit
  refine top_record_of_launch_of_direct a Q I u seed launch ?_ tagged
  intro q hq
  rw [sameHash,← ref]
  exact DirectGate.read attached keep (bank a Q)
    (show DirectGate.Fixed (r.menu src.menu src.hash) from fixed) hq

theorem paid_receipt_cascade_of_direct (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {x : Paid} {d w ring : MachineState} (launch : Launch x d w)
    (cut : RingCut x d w ring)
    {raw : RawTable} {H : Hash} (coeff : CoeffAt x.sk raw x.h) (sch : Scheduled raw H x.h)
    (direct : ∀ q, DirectGate.Direct q → x.h q = u.reference (bank a Q) q)
    (endpoints : ∀ (l : Layer) (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber x.p l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo raw H (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q)
    (b₃ : Opp 3)
    (initial : rec3 (bank a Q) (paidBase (bank a Q) I)
      (shift a Q seed u.posteriorOrdinary) = some b₃)
    (launchCarry : readTarget w = (outCarry 3 (by decide) b₃ x.p.2.2.2).val) :
    let y := shift a Q seed u.posteriorOrdinary
    let C := paidBase (bank a Q) I
    ∃ b : Opp 0,
      rec0 (bank a Q) C x.p.2 y = some b ∧ clearAt (bank a Q) C x.p y ∧
        (ownerCarry (bank a Q) C x.p y).val = (result x .ht0).2.2 := by
  intro y C
  let hb := bank a Q
  let c₂ := outCarry 3 (by decide) b₃ x.p.2.2.2
  obtain ⟨_,s₂,_,search₂,one₂⟩ := ReturnChoice.Source.ringSearches cut .ht2
  have caller₂ : s₂ = w := search₂.entry.prior
  have target₂ : readTarget s₂ = c₂.val := (congrArg readTarget caller₂).trans launchCarry
  obtain ⟨_,b₂,record₂,match₂,output₂⟩ :=
    paid_record_of_search_of_direct a Q u seed launch search₂ one₂
      coeff sch direct c₂ target₂ (endpoints .ht2)
  have sel₂ : (top hb C).next hb (fun d t c => ((C.ht2 d).successes t c).select) x.p.2.2.2 y =
      some b₂ := by
    have tag₂ : (top hb C).tag hb x.p.2.2.2 y =
        some (x.p.2.2.2,tau hb 2 x.p.2.2.2.val y,c₂) := by
      change (rec3 hb C y).map _ = _
      rw [initial] <;> rfl
    rw [Step.next, tag₂, Option.bind_some]
    exact Cylinders.select_of_success _ record₂ match₂

  let c₁ := outCarry 2 (by decide) b₂ x.p.2.2.1
  obtain ⟨_,s₁,_,search₁,one₁⟩ := ReturnChoice.Source.ringSearches cut .ht1
  have target₁ : readTarget s₁ = c₁.val := by
    rcases search₁.entry.target with ⟨impossible,_⟩ | carry
    · cases impossible
    · exact carry.trans (output₂ x.p.2.2.1 rfl)
  obtain ⟨_,b₁,record₁,match₁,output₁⟩ :=
    paid_record_of_search_of_direct a Q u seed launch search₁ one₁
      coeff sch direct c₁ target₁ (endpoints .ht1)
  have sel₁ : (suffix hb C).next hb (fun d t c => ((C.ht1 d).successes t c).select) x.p.2.2 y =
      some b₁ := by
    have tag₁ : (suffix hb C).tag hb x.p.2.2 y =
        some (x.p.2.2,tau hb 1 (treeNumber x.p .ht1) y,c₁) := by
      change ((top hb C).next hb (fun d t c => ((C.ht2 d).successes t c).select)
        x.p.2.2.2 y).map _ = _
      rw [sel₂] <;> rfl
    rw [Step.next, tag₁, Option.bind_some]
    exact Cylinders.select_of_success _ record₁ match₁

  let c₀ := outCarry 1 (by decide) b₁ x.p.2.1
  obtain ⟨_,s₀,_,search₀,one₀⟩ := ReturnChoice.Source.ringSearches cut .ht0
  have target₀ : readTarget s₀ = c₀.val := by
    rcases search₀.entry.target with ⟨impossible,_⟩ | carry
    · cases impossible
    · exact carry.trans (output₁ x.p.2.1 rfl)
  obtain ⟨_,b₀,record₀,match₀,output₀⟩ :=
    paid_record_of_search_of_direct a Q u seed launch search₀ one₀
      coeff sch direct c₀ target₀ (endpoints .ht0)
  have sel₀ : rec0 hb C x.p.2 y = some b₀ := by
    have tag₀ : (branch hb C).tag hb x.p.2 y =
        some (x.p.2,tau hb 0 (treeNumber x.p .ht0) y,c₀) := by
      change ((suffix hb C).next hb (fun d t c => ((C.ht1 d).successes t c).select)
        x.p.2.2 y).map _ = _
      rw [sel₁] <;> rfl
    rw [rec0, Step.next, tag₀, Option.bind_some]
    exact Cylinders.select_of_success _ record₀ match₀
  obtain ⟨clear,owner⟩ := clear_ownerCarry_of_rec0 hb C y x.p sel₀
  refine ⟨b₀,sel₀,clear,?_⟩
  change (ownerCarry hb C x.p y).val = _
  rw [owner]
  exact (output₀ x.p.1 rfl).symm

theorem paid_receipt_cascade (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (ref : src.hash = u.reference (bank a Q))
    (fixed : DirectGate.Fixed src.menu)
    {x : Paid} {d w ring : MachineState} (launch : Launch x d w)
    (cut : RingCut x d w ring)
    (sameHash : x.h = trial.h) (coeff : CoeffAt x.sk src.raw x.h)
    (sch : Scheduled src.raw src.hash x.h)
    (endpoints : ∀ (l : Layer) (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber x.p l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q)
    (b₃ : Opp 3)
    (initial : rec3 (bank a Q) (paidBase (bank a Q) I)
      (shift a Q seed u.posteriorOrdinary) = some b₃)
    (launchCarry : readTarget w = (outCarry 3 (by decide) b₃ x.p.2.2.2).val) :
    let y := shift a Q seed u.posteriorOrdinary
    let C := paidBase (bank a Q) I
    ∃ b : Opp 0,
      rec0 (bank a Q) C x.p.2 y = some b ∧ clearAt (bank a Q) C x.p y ∧
        (ownerCarry (bank a Q) C x.p y).val = (result x .ht0).2.2 := by
  have direct (q : Query) (hq : DirectGate.Direct q) : x.h q = u.reference (bank a Q) q := by
    rw [sameHash,← ref]
    obtain ⟨_,_,_,_,_,_,_,r,attached,_,keep⟩ := fit
    exact DirectGate.read attached keep (bank a Q)
      (show DirectGate.Fixed (r.menu src.menu src.hash) from fixed) hq
  exact paid_receipt_cascade_of_direct a Q I u seed launch cut coeff sch direct
    endpoints b₃ initial launchCarry

private theorem record_of_select {J : Type} {l : ℕ} (C : Cylinders J l)
    {v : J → Ans} {b : Opp l} (selected : C.select v = some b) :
    ∃ r, C.success r b ∧ Cylinders.matchesBlock r v := by
  unfold Cylinders.select at selected
  split at selected
  next e =>
    have eq := Option.some.inj selected
    rw [← eq]
    exact e.choose_spec
  next => cases selected

private theorem physical_handoff_of_tree_success
    {x : Paid} {d w before s t : MachineState} {l : Layer}
    (launch : Launch x d w) (incoming : Chain x d w l before)
    (search : Search x d w l (input x l) before s t)
    (pc : (treeRun x.h before l).1.pc = successPC l) :
    ∃ z, HandedAt x d w l (input x l) before s t (result x l).2.2
      (treeRun x.h before l).1 z := by
  have bit : (result x l).2.1 = true := (flag x l).2 (by
    by_contra bad
    have miss := (lowerBodyBank launch incoming.facts.2.1).2.1.2 bad
    have other : (treeRun x.h before l).1.pc = missPC l :=
      miss.pc.trans (by cases l <;> rfl)
    have impossible := pc.symm.trans other
    cases l <;> exact absurd impossible (by decide))
  exact search.carry bit

private theorem physicalLayer_of_selected (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {x : Paid} {d w before : MachineState} {p : Place} {l : Layer}
    (launch : Launch x d w) (incoming : Chain x d w l before)
    (sameRow : addr (rowIndex l).val x.p = addr (rowIndex l).val p)
    {raw : RawTable} {H : Hash} (coeff : CoeffAt x.sk raw x.h) (sch : Scheduled raw H x.h)
    (direct : ∀ q, DirectGate.Direct q → x.h q = u.reference (bank a Q) q)
    (endpoints : ∀ (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber x.p l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo raw H (domain a Q)).reference (bank a Q) q =
        u.reference (bank a Q) q)
    {c : Fin (newCT (layerNumber l).succ.val)}
    (target : ∀ caller, Entry x d w l (input x l) before caller → readTarget caller = c.val)
    {r : PaidCell (domain a Q) p l → Option Ans} {b : Opp (layerNumber l).val}
    (record : paidHit p l
      (tau (bank a Q) (layerNumber l).val (treeNumber x.p l) (shift a Q seed u.posteriorOrdinary))
      c r b)
    (matchedBlock : Cylinders.matchesBlock r (fun j => shift a Q seed u.posteriorOrdinary j.val)) :
    ∃ s t z, HandedAt x d w l (input x l) before s t (result x l).2.2
      (treeRun x.h before l).1 z ∧
      ∀ i : Fin (leaves (layerNumber l).val), row x.p l = i.val →
        (result x l).2.2 = (b i).val % newCT (layerNumber l).val := by
  have inc := incoming.facts.2.1
  obtain ⟨s,t,search⟩ := search launch inc
  obtain ⟨pc,out⟩ :=
    fitted_entry_success_of_matched a Q u seed launch search.entry sameRow coeff sch direct endpoints
      (target s search.entry) record matchedBlock
  obtain ⟨z,hand⟩ := physical_handoff_of_tree_success launch incoming search pc
  exact ⟨s,t,z,hand,fun i hi => hand.step.1.symm.trans (out i hi)⟩

private theorem physicalLayer_of_clear (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {x : Paid} {d w before : MachineState} {p : Place} {l : Layer}
    (launch : Launch x d w) (incoming : Chain x d w l before)
    (sameRow : addr (rowIndex l).val x.p = addr (rowIndex l).val p)
    {raw : RawTable} {H : Hash} (coeff : CoeffAt x.sk raw x.h) (sch : Scheduled raw H x.h)
    (direct : ∀ q, DirectGate.Direct q → x.h q = u.reference (bank a Q) q)
    (endpoints : ∀ (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber x.p l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo raw H (domain a Q)).reference (bank a Q) q =
        u.reference (bank a Q) q)
    {c : Fin (newCT (layerNumber l).succ.val)}
    (target : ∀ caller, Entry x d w l (input x l) before caller → readTarget caller = c.val)
    (noMiss : ¬ paidVisit p l
      (tau (bank a Q) (layerNumber l).val (treeNumber x.p l) (shift a Q seed u.posteriorOrdinary))
      c (fun j => shift a Q seed u.posteriorOrdinary j.val)) :
    let tag := tau (bank a Q) (layerNumber l).val (treeNumber x.p l)
      (shift a Q seed u.posteriorOrdinary)
    ∃ (b : Opp (layerNumber l).val) (r : PaidCell (domain a Q) p l → Option Ans) s t z,
      paidHit p l tag c r b ∧
      Cylinders.matchesBlock r (fun j => shift a Q seed u.posteriorOrdinary j.val) ∧
      HandedAt x d w l (input x l) before s t (result x l).2.2 (treeRun x.h before l).1 z ∧
      ∀ i : Fin (leaves (layerNumber l).val), row x.p l = i.val →
        (result x l).2.2 = (b i).val % newCT (layerNumber l).val := by
  intro tag
  obtain ⟨s,t,search⟩ := search launch incoming.facts.2.1
  obtain ⟨r,b,found,matchedBlock,pc,out⟩ :=
    fitted_entry_record_of_noMiss a Q u seed launch search.entry sameRow coeff sch direct endpoints
      (target s search.entry) noMiss
  obtain ⟨z,hand⟩ := physical_handoff_of_tree_success launch incoming search pc
  exact ⟨b,r,s,t,z,found,matchedBlock,hand,fun i hi => hand.step.1.symm.trans (out i hi)⟩

theorem measured_paid_ringCut (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {x : Paid} {d w : MachineState} (launch : Launch x d w) (arrived : Arrived x.t x.h w)
    {raw : RawTable} {H : Hash} (coeff : CoeffAt x.sk raw x.h) (sch : Scheduled raw H x.h)
    (direct : ∀ q, DirectGate.Direct q → x.h q = u.reference (bank a Q) q)
    (endpoints : ∀ (l : Layer) (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber x.p l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo raw H (domain a Q)).reference (bank a Q) q =
        u.reference (bank a Q) q)
    {b₃ : Opp 3} (initial : rec3 (bank a Q) (paidBase (bank a Q) I)
      (shift a Q seed u.posteriorOrdinary) = some b₃)
    (launchCarry : readTarget w = (outCarry 3 (by decide) b₃ x.p.2.2.2).val)
    {b₀ : Opp 0} (last : rec0 (bank a Q) (paidBase (bank a Q) I) x.p.2
      (shift a Q seed u.posteriorOrdinary) = some b₀) :
    ∃ v, RingCut x d w v ∧
      (ownerCarry (bank a Q) (paidBase (bank a Q) I) x.p
        (shift a Q seed u.posteriorOrdinary)).val = (result x .ht0).2.2 := by
  let hb := bank a Q
  let C := paidBase hb I
  let y := shift a Q seed u.posteriorOrdinary
  obtain ⟨on₁,_⟩ := Step.next_some_clear hb (branch hb C) C.ht0 rfl last
  change ((suffix hb C).next hb (fun s t c => ((C.ht1 s).successes t c).select)
    x.p.2.2 y).isSome = true at on₁
  obtain ⟨b₁,sel₁⟩ := Option.isSome_iff_exists.mp on₁
  obtain ⟨on₂,_⟩ := Step.next_some_clear hb (suffix hb C) C.ht1 rfl sel₁
  change ((top hb C).next hb (fun d t c => ((C.ht2 d).successes t c).select)
    x.p.2.2.2 y).isSome = true at on₂
  obtain ⟨b₂,sel₂⟩ := Option.isSome_iff_exists.mp on₂
  let c₂ := outCarry 3 (by decide) b₃ x.p.2.2.2
  let c₁ := outCarry 2 (by decide) b₂ x.p.2.2.1
  let c₀ := outCarry 1 (by decide) b₁ x.p.2.1
  have tag₂ : (top hb C).tag hb x.p.2.2.2 y =
      some (x.p.2.2.2,tau hb 2 x.p.2.2.2.val y,c₂) := by
    change (rec3 hb C y).map _ = _
    rw [initial] <;> rfl
  have tag₁ : (suffix hb C).tag hb x.p.2.2 y =
      some (x.p.2.2,tau hb 1 (treeNumber x.p .ht1) y,c₁) := by
    change ((top hb C).next hb (fun d t c => ((C.ht2 d).successes t c).select)
      x.p.2.2.2 y).map _ = _
    rw [sel₂] <;> rfl
  have tag₀ : (branch hb C).tag hb x.p.2 y =
      some (x.p.2,tau hb 0 (treeNumber x.p .ht0) y,c₀) := by
    change ((suffix hb C).next hb (fun s t c => ((C.ht1 s).successes t c).select)
      x.p.2.2 y).map _ = _
    rw [sel₁] <;> rfl
  rw [Step.next,tag₂,Option.bind_some] at sel₂
  rw [Step.next,tag₁,Option.bind_some] at sel₁
  have sel₀ := last
  rw [rec0,Step.next,tag₀,Option.bind_some] at sel₀
  obtain ⟨r₂,record₂,match₂⟩ := record_of_select _ sel₂
  obtain ⟨r₁,record₁,match₁⟩ := record_of_select _ sel₁
  obtain ⟨r₀,record₀,match₀⟩ := record_of_select _ sel₀
  have chain₂ : Chain x d w .ht2 w := .top arrived
  have target₂ (s : MachineState) (e : Entry x d w .ht2 (input x .ht2) w s) :
      readTarget s = c₂.val :=
    (congrArg readTarget (show s = w from e.prior)).trans launchCarry
  obtain ⟨s₂,t₂,z₂,hand₂,out₂⟩ := physicalLayer_of_selected a Q u seed (p := (0,0,0,x.p.2.2.2)) launch chain₂ rfl
    coeff sch direct (endpoints .ht2) target₂ (r := r₂) record₂ match₂
  let v₂ := (treeRun x.h w .ht2).1
  have chain₁ : Chain x d w .ht1 v₂ := .mid chain₂ hand₂
  have target₁ (s : MachineState) (e : Entry x d w .ht1 (input x .ht1) v₂ s) :
      readTarget s = c₁.val := by
    rcases e.target with ⟨bad,_⟩ | carry
    · cases bad
    · exact carry.trans (out₂ x.p.2.2.1 rfl)
  obtain ⟨s₁,t₁,z₁,hand₁,out₁⟩ := physicalLayer_of_selected a Q u seed (p := (0,0,x.p.2.2)) launch chain₁ rfl
    coeff sch direct (endpoints .ht1) target₁ (r := r₁) record₁ match₁
  let v₁ := (treeRun x.h v₂ .ht1).1
  have chain₀ : Chain x d w .ht0 v₁ := .low chain₁ hand₁
  have target₀ (s : MachineState) (e : Entry x d w .ht0 (input x .ht0) v₁ s) :
      readTarget s = c₀.val := by
    rcases e.target with ⟨bad,_⟩ | carry
    · cases bad
    · exact carry.trans (out₁ x.p.2.1 rfl)
  obtain ⟨s₀,t₀,z₀,hand₀,out₀⟩ := physicalLayer_of_selected a Q u seed (p := (0,x.p.2)) launch chain₀ rfl
    coeff sch direct (endpoints .ht0) target₀ (r := r₀) record₀ match₀
  refine ⟨(treeRun x.h v₁ .ht0).1,⟨v₁,s₀,t₀,z₀,chain₀,hand₀⟩,?_⟩
  obtain ⟨_,carry⟩ := clear_ownerCarry_of_rec0 hb C y x.p last
  change (ownerCarry hb C x.p y).val = _
  rw [carry]
  exact (out₀ x.p.1 rfl).symm

theorem clear_paid_ringCut (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {x : Paid} {d w : MachineState} (launch : Launch x d w) (arrived : Arrived x.t x.h w)
    {raw : RawTable} {H : Hash} (coeff : CoeffAt x.sk raw x.h) (sch : Scheduled raw H x.h)
    (direct : ∀ q, DirectGate.Direct q → x.h q = u.reference (bank a Q) q)
    (endpoints : ∀ (l : Layer) (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber x.p l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo raw H (domain a Q)).reference (bank a Q) q =
        u.reference (bank a Q) q)
    {b₃ : Opp 3} (initial : rec3 (bank a Q) (paidBase (bank a Q) I)
      (shift a Q seed u.posteriorOrdinary) = some b₃)
    (launchCarry : readTarget w = (outCarry 3 (by decide) b₃ x.p.2.2.2).val)
    (clear : clearAt (bank a Q) (paidBase (bank a Q) I) x.p
      (shift a Q seed u.posteriorOrdinary)) :
    ∃ (b₀ : Opp 0) v, rec0 (bank a Q) (paidBase (bank a Q) I) x.p.2
      (shift a Q seed u.posteriorOrdinary) = some b₀ ∧ RingCut x d w v ∧
      (ownerCarry (bank a Q) (paidBase (bank a Q) I) x.p
        (shift a Q seed u.posteriorOrdinary)).val = (result x .ht0).2.2 := by
  let hb := bank a Q
  let C := paidBase hb I
  let y := shift a Q seed u.posteriorOrdinary
  let c₂ := outCarry 3 (by decide) b₃ x.p.2.2.2
  let tag₂ := tau hb 2 x.p.2.2.2.val y
  have topTag : (top hb C).tag hb x.p.2.2.2 y = some (x.p.2.2.2,tag₂,c₂) := by
    change (rec3 hb C y).map _ = _
    rw [initial] <;> rfl
  have noMiss₂ : ¬ paidVisit (D := domain a Q) (0,0,0,x.p.2.2.2) .ht2 tag₂ c₂
      (fun j => y j.val) := by
    intro miss
    apply clear.2.2
    refine ⟨?_,tag₂,c₂,topTag,miss⟩
    change (rec3 hb C y).isSome = true
    rw [initial] <;> rfl
  have chain₂ : Chain x d w .ht2 w := .top arrived
  have target₂ (s : MachineState) (e : Entry x d w .ht2 (input x .ht2) w s) :
      readTarget s = c₂.val :=
    (congrArg readTarget (show s = w from e.prior)).trans launchCarry
  obtain ⟨b₂,r₂,s₂,t₂,z₂,record₂,match₂,hand₂,out₂⟩ :=
    physicalLayer_of_clear a Q u seed (p := (0,0,0,x.p.2.2.2)) launch chain₂ rfl
      coeff sch direct (endpoints .ht2) target₂ noMiss₂
  have sel₂ : (top hb C).next hb (fun d t c => ((C.ht2 d).successes t c).select) x.p.2.2.2 y =
      some b₂ := by
    rw [Step.next,topTag,Option.bind_some]
    exact Cylinders.select_of_success _ record₂ match₂

  let c₁ := outCarry 2 (by decide) b₂ x.p.2.2.1
  let tag₁ := tau hb 1 (treeNumber x.p .ht1) y
  have suffixTag : (suffix hb C).tag hb x.p.2.2 y = some (x.p.2.2,tag₁,c₁) := by
    change ((top hb C).next hb (fun d t c => ((C.ht2 d).successes t c).select)
      x.p.2.2.2 y).map _ = _
    rw [sel₂] <;> rfl
  have noMiss₁ : ¬ paidVisit (D := domain a Q) (0,0,x.p.2.2) .ht1 tag₁ c₁
      (fun j => y j.val) := by
    intro miss
    apply clear.2.1
    refine ⟨?_,tag₁,c₁,suffixTag,miss⟩
    change ((top hb C).next hb (fun d t c => ((C.ht2 d).successes t c).select)
      x.p.2.2.2 y).isSome = true
    rw [sel₂] <;> rfl
  let v₂ := (treeRun x.h w .ht2).1
  have chain₁ : Chain x d w .ht1 v₂ := .mid chain₂ hand₂
  have target₁ (s : MachineState) (e : Entry x d w .ht1 (input x .ht1) v₂ s) :
      readTarget s = c₁.val := by
    rcases e.target with ⟨bad,_⟩ | carry
    · cases bad
    · exact carry.trans (out₂ x.p.2.2.1 rfl)
  obtain ⟨b₁,r₁,s₁,t₁,z₁,record₁,match₁,hand₁,out₁⟩ :=
    physicalLayer_of_clear a Q u seed (p := (0,0,x.p.2.2)) launch chain₁ rfl
      coeff sch direct (endpoints .ht1) target₁ noMiss₁
  have sel₁ : (suffix hb C).next hb (fun s t c => ((C.ht1 s).successes t c).select) x.p.2.2 y =
      some b₁ := by
    rw [Step.next,suffixTag,Option.bind_some]
    exact Cylinders.select_of_success _ record₁ match₁

  let c₀ := outCarry 1 (by decide) b₁ x.p.2.1
  let tag₀ := tau hb 0 (treeNumber x.p .ht0) y
  have branchTag : (branch hb C).tag hb x.p.2 y = some (x.p.2,tag₀,c₀) := by
    change ((suffix hb C).next hb (fun s t c => ((C.ht1 s).successes t c).select)
      x.p.2.2 y).map _ = _
    rw [sel₁] <;> rfl
  have noMiss₀ : ¬ paidVisit (D := domain a Q) (0,x.p.2) .ht0 tag₀ c₀
      (fun j => y j.val) := by
    intro miss
    apply clear.1
    refine ⟨?_,tag₀,c₀,branchTag,miss⟩
    change ((suffix hb C).next hb (fun s t c => ((C.ht1 s).successes t c).select)
      x.p.2.2 y).isSome = true
    rw [sel₁] <;> rfl
  let v₁ := (treeRun x.h v₂ .ht1).1
  have chain₀ : Chain x d w .ht0 v₁ := .low chain₁ hand₁
  have target₀ (s : MachineState) (e : Entry x d w .ht0 (input x .ht0) v₁ s) :
      readTarget s = c₀.val := by
    rcases e.target with ⟨bad,_⟩ | carry
    · cases bad
    · exact carry.trans (out₁ x.p.2.1 rfl)
  obtain ⟨b₀,r₀,s₀,t₀,z₀,record₀,match₀,hand₀,out₀⟩ :=
    physicalLayer_of_clear a Q u seed (p := (0,x.p.2)) launch chain₀ rfl
      coeff sch direct (endpoints .ht0) target₀ noMiss₀
  have sel₀ : rec0 hb C x.p.2 y = some b₀ := by
    rw [rec0,Step.next,branchTag,Option.bind_some]
    exact Cylinders.select_of_success _ record₀ match₀
  refine ⟨b₀,(treeRun x.h v₁ .ht0).1,sel₀,⟨v₁,s₀,t₀,z₀,chain₀,hand₀⟩,?_⟩
  obtain ⟨_,carry⟩ := clear_ownerCarry_of_rec0 hb C y x.p sel₀
  change (ownerCarry hb C x.p y).val = _
  rw [carry]
  exact (out₀ x.p.1 rfl).symm

#print axioms top_record_of_launch_of_direct
#print axioms top_record_of_fitted_launch
#print axioms paid_receipt_cascade_of_direct
#print axioms paid_receipt_cascade
#print axioms measured_paid_ringCut
#print axioms clear_paid_ringCut

end
end Uniform2752.Reader.Prep.Measure.Snapshot
