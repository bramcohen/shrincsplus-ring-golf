import ReaderCanonicalPaidStep2752
import ReaderCanonicalTopTriples2752
import Uniform2752NonceOneSidedRing

/-! The canonical row invariant along the actual paid chain. -/
namespace Uniform2752.Reader.PaidCylinder
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (row)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (rowIndex readTarget)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Launch Entry)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
  (HandedAt Search Chain Zero RingCut result)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open _root_.Alias29.U2752.LogHeap.Logical.Traverse (treeNumber)
open _root_.Uniform2752.Digest (Place)
open _root_.Uniform2752.CountScreen (newCT)
open _root_.Uniform2752.GiveUp.LogRows (addr)
open _root_.Uniform2752.Reader.PlaceLayers (idxL)
open _root_.Uniform2752.Reader.PM.UpperWalk (feedAt)
open _root_.Uniform2752.Reuse.Mask.LogRows
  (Calls Opp leaves endpoint stop tau rec3 rec0 outCarry J_HT3 fullBlock
   paidVisit top suffix branch Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source
  (RingBackground)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (canonicalFirstCarry)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4100000

def upperRepresentative (p : Place) : Layer → Place
  | .ht2 => (0,0,0,p.2.2.2)
  | .ht1 => (0,0,p.2.2)
  | .ht0 => (0,p.2)

structure CanonicalUpperTable {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (raw : RawTable) (H : Hash) (x : Paid) (Y : D → Ans) : Prop where
  topWord : ∀ (i : Fin (leaves 3)) (j : Fin 3),
    Y (endpoint hb 3 0 i j) = feedAt raw H (idxL 3 0 i.val (19+j.val) (stop 3))
  lowerWord : ∀ (l : Layer) (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
    let L := (layerNumber l).val
    let n := treeNumber x.p l
    Y (endpoint hb L n i j) = feedAt raw H (idxL L n i.val (18+L%2+j.val) (stop L))
  topBlock : ∀ j : J_HT3 D, Y j.val = x.h j.val.val
  lowerBlock : ∀ l : Layer,
    fullBlock (fun j : PaidCell D (upperRepresentative x.p l) l => Y j.val) x.h

variable {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (C : Calls D) (p : Place) (Y : D → Ans)

private def beforeRecord : (l : Layer) → Option (Opp ((layerNumber l).val+1))
  | .ht2 => rec3 hb C Y
  | .ht1 => (suffix hb C).prev p.2.2 Y
  | .ht0 => (branch hb C).prev p.2 Y

private def afterRecord : (l : Layer) → Option (Opp (layerNumber l).val)
  | .ht2 => (suffix hb C).prev p.2.2 Y
  | .ht1 => (branch hb C).prev p.2 Y
  | .ht0 => rec0 hb C p.2 Y

private def inSlot (p : Place) : (l : Layer) → Fin (leaves ((layerNumber l).val+1))
  | .ht2 => p.2.2.2
  | .ht1 => p.2.2.1
  | .ht0 => p.2.1

private def outSlot (p : Place) : (l : Layer) → Fin (leaves (layerNumber l).val)
  | .ht2 => p.2.2.1
  | .ht1 => p.2.1
  | .ht0 => p.1

private def carryIn (p : Place) (l : Layer) (o : Opp ((layerNumber l).val+1)) :
    Fin (newCT ((layerNumber l).val+1)) :=
  outCarry _ (by cases l <;> decide) o (inSlot p l)

def upperZero : Layer → Prop
  | .ht2 => (Ut₀ hb C).W p.2.2.2 Y
  | .ht1 => (Us₀ hb C).W p.2.2 Y
  | .ht0 => (Ub₀ hb C).W p.2 Y

def earlierUpperPass : Layer → Prop
  | .ht2 => True
  | .ht1 => ¬ upperZero hb C p Y .ht2
  | .ht0 => ¬ upperZero hb C p Y .ht2 ∧ ¬ upperZero hb C p Y .ht1

private def incomingTarget (x : Paid) (w : MachineState) : Layer → ℕ
  | .ht2 => readTarget w
  | .ht1 => Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.input x .ht1
  | .ht0 => Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.input x .ht0

private theorem entryTarget {x : Paid} {d w u o : MachineState} {l : Layer}
    (e : Entry x d w l (Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.input x l) u o) :
    readTarget o = incomingTarget x w l := by
  cases l with
  | ht2 => exact congrArg readTarget e.prior
  | ht1 => exact e.target.resolve_left (by rintro ⟨h,_⟩; cases h)
  | ht0 => exact e.target.resolve_left (by rintro ⟨h,_⟩; cases h)

private theorem zero_iff {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {l : Layer} {prev : Opp ((layerNumber l).val+1)}
    (on : beforeRecord hb (paidBase hb input) p Y l = some prev) :
    upperZero hb (paidBase hb input) p Y l ↔
      paidVisit (upperRepresentative p l) l (tau hb (layerNumber l).val (treeNumber p l) Y)
        (carryIn p l prev) (fun j => Y j.val) := by
  cases l with
  | ht2 => exact (top hb (paidBase hb input)).row_at_prev hb on
  | ht1 => exact (suffix hb (paidBase hb input)).row_at_prev hb on
  | ht0 => exact (branch hb (paidBase hb input)).row_at_prev hb on

private theorem after_eq {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {l : Layer} {prev : Opp ((layerNumber l).val+1)}
    (on : beforeRecord hb (paidBase hb input) p Y l = some prev) :
    afterRecord hb (paidBase hb input) p Y l =
      (paidCylinders (upperRepresentative p l) l (tau hb (layerNumber l).val (treeNumber p l) Y)
        (carryIn p l prev)).select (fun j => Y j.val) := by
  let data := paidBase hb input
  cases l with
  | ht2 =>
      exact (top hb data).next_at_prev hb on (fun d t c => ((data.ht2 d).successes t c).select)
  | ht1 =>
      exact (suffix hb data).next_at_prev hb on (fun s t c => ((data.ht1 s).successes t c).select)
  | ht0 =>
      exact (branch hb data).next_at_prev hb on (fun b t c => ((data.ht0 b).successes t c).select)

variable (input : ShrincsGolf.Input legacy2752.sizes .sign)
    {x : Paid} {raw : RawTable} {H : Hash} {d w : MachineState}
    (launch : Launch x d w) (bg : RingBackground raw H x) (table : CanonicalUpperTable hb raw H x Y)

local notation "calls" => paidBase hb input
local notation "paymentInput" => Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.input

include launch bg table in
private theorem handedRow {l : Layer} {u o t v z : MachineState} {target : ℕ}
    (handoff : HandedAt x d w l (paymentInput x l) u o t target v z)
    {prev : Opp ((layerNumber l).val+1)}
    (on : beforeRecord hb calls x.p Y l = some prev)
    (carry : incomingTarget x w l = (carryIn x.p l prev).val) :
    ∃ next, afterRecord hb calls x.p Y l = some next ∧
      ¬ upperZero hb calls x.p Y l ∧
      target = (next (outSlot x.p l)).val % newCT (layerNumber l).val := by
  obtain ⟨_,_,_,tagged⟩ := handoff.search.entry.canonicalBuilder hb bg.2.1 bg.2.2.1 Y
    (table.lowerWord l)
  have same : addr (rowIndex l).val x.p = addr (rowIndex l).val (upperRepresentative x.p l) := by
    cases l <;> rfl
  have entry := (entryTarget handoff.search.entry).trans carry
  obtain ⟨next,chosen,off,output⟩ := paidSelect_of_handoff hb launch handoff same entry tagged
    (fun j => Y j.val) (table.lowerBlock l)
  refine ⟨next,(after_eq hb x.p Y on).trans chosen,fun zero => off ((zero_iff hb x.p Y on).mp zero),?_⟩
  exact output (outSlot x.p l) (by cases l <;> rfl)

include launch bg table in
private theorem zeroRow {l : Layer} {u o t : MachineState}
    (search : Search x d w l (paymentInput x l) u o t) (zero : t.getReg .x10 = 0)
    {prev : Opp ((layerNumber l).val+1)}
    (on : beforeRecord hb calls x.p Y l = some prev)
    (carry : incomingTarget x w l = (carryIn x.p l prev).val) :
    upperZero hb calls x.p Y l := by
  obtain ⟨_,_,_,tagged⟩ := search.entry.canonicalBuilder hb bg.2.1 bg.2.2.1 Y (table.lowerWord l)
  have same : addr (rowIndex l).val x.p = addr (rowIndex l).val (upperRepresentative x.p l) := by
    cases l <;> rfl
  apply (zero_iff hb x.p Y on).mpr
  exact paidVisit_of_search_zero launch search zero same ((entryTarget search.entry).trans carry)
    tagged (fun j => Y j.val) (table.lowerBlock l)

include launch bg table in
private theorem chainRows {l : Layer} {u : MachineState} (chain : Chain x d w l u) :
    (∃ prev, beforeRecord hb calls x.p Y l = some prev ∧
      incomingTarget x w l = (carryIn x.p l prev).val) ∧ earlierUpperPass hb calls x.p Y l := by
  induction chain with
  | top _ =>
      obtain ⟨prev, selected, carry⟩ := canonicalFirstCarry hb input raw H Y launch
        bg.1 table.topWord table.topBlock
      exact ⟨⟨prev,selected,carry⟩,trivial⟩
  | mid _ handoff ih =>
      obtain ⟨⟨prev,on,carry⟩,_⟩ := ih
      obtain ⟨next,selected,off,target⟩ := handedRow hb Y input launch bg table handoff on carry
      exact ⟨⟨next,selected,target⟩,off⟩
  | low _ handoff ih =>
      obtain ⟨⟨prev,on,carry⟩,topPass⟩ := ih
      obtain ⟨next,selected,off,target⟩ := handedRow hb Y input launch bg table handoff on carry
      exact ⟨⟨next,selected,target⟩,topPass,off⟩

include launch bg table in
theorem canonicalUpperZero {l : Layer} {t : MachineState} (zero : Zero x d w l t) :
    upperZero hb calls x.p Y l ∧ earlierUpperPass hb calls x.p Y l := by
  obtain ⟨u,o,chain,search,off⟩ := zero
  obtain ⟨⟨prev,on,carry⟩,past⟩ := chainRows hb Y input launch bg table chain
  exact ⟨zeroRow hb Y input launch bg table search off on carry,past⟩

include launch bg table in
theorem canonicalOwnerCarry {v : MachineState} (cut : RingCut x d w v) :
    ¬ (Ut₀ hb calls).W x.p.2.2.2 Y ∧ ¬ (Us₀ hb calls).W x.p.2.2 Y ∧ ¬ (Ub₀ hb calls).W x.p.2 Y ∧
      (∃ o, rec0 hb calls x.p.2 Y = some o) ∧
      ((Uo₀ hb calls).t x.p Y).2.val = (result x .ht0).2.2 := by
  obtain ⟨u,o,t,z,chain,handoff⟩ := cut
  obtain ⟨⟨prev,on,carry⟩,topPass,suffixPass⟩ := chainRows hb Y input launch bg table chain
  obtain ⟨next,selected,off,target⟩ := handedRow hb Y input launch bg table handoff on carry
  have rec : rec0 hb calls x.p.2 Y = some next := selected
  refine ⟨topPass,suffixPass,off,⟨next,rec⟩,?_⟩
  change (((rec0 hb calls x.p.2 Y).map (fun o => outCarry 0 (by decide) o x.p.1)).getD
    ⟨0,by decide⟩).val = _
  rw [rec]
  exact target.symm

#print axioms canonicalUpperZero
#print axioms canonicalOwnerCarry
end
end Uniform2752.Reader.PaidCylinder
