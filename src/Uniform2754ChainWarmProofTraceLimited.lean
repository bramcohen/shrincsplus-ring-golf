import Uniform2754ChainWarmProofTraceCube16B8
import Uniform2754ChainWarmProofTracePackedStep
import Uniform2754ChainWarmProofTraceEndTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws


namespace Forward.Limit
open Machine (State)
open RoundedRates (Prices Trio via terminal terminalEq mergeAll)

def limit (K : PolicyRow) : PolicyRow := fun p s =>
  if p < 6 then constrain K p 9 s else K p s

def run (V : Prices) (unit u q k scale : ℕ) (K : PolicyRow) : ℕ → State
  | 0 => Machine.initial u q scale (Machine.gate q (limit K))
  | 1 => RoundedRates.advance (V u 6) unit u q k 6 (u^q) scale
      (Machine.gate q (limit K)) (Machine.initial u q scale (Machine.gate q (limit K)))
  | t+2 => advance 9 (V u (5-t)) unit u q k (5-t) scale
      (Machine.gate q (limit K)) (run V unit u q k scale K (t+1))

theorem runValid (V : Prices) (unit u q k scale : ℕ) (K : PolicyRow) (t : ℕ) :
    (run V unit u q k scale K t).valid q := by
  match t with
  | 0 => exact RoundedRates.runValid V unit u q k scale (limit K) 0
  | 1 => exact RoundedRates.runValid V unit u q k scale (limit K) 1
  | t+2 => rw [run];exact valid _ _ _ _ _ _ _ _ _ _

def tableAt (V : Prices) (unit u q k scale : ℕ) (K : PolicyRow) (p : ℕ) :=
  (run V unit u q k scale K (7-p)).read q (Machine.den u q scale (7-p)) scale

theorem propagate {unit u q scale : ℕ} (V : Prices) (safe : RoundedRates.Safe V unit) (k : ℕ) (K : PolicyRow)
    (hu : Width u) (hq : q ≤ 28) (hi : 0 < scale) (hp : 0 < unit)
    (p : ℕ) (h : p < 7) :
    Below q (push u k q (lanes shelf unit u) (Machine.gate q (limit K)) p (tableAt V unit u q k scale K (p+1)))
      (tableAt V unit u q k scale K p) := by

  by_cases h6 : p=6
  · subst p
    exact RoundedRates.propagate V safe k (limit K) hu hq hi hp 6 (by decide)
  let t := 5-p
  have a : 7-p=t+2 := by unfold t;omega
  have b : 7-(p+1)=t+1 := by unfold t;omega
  have c : 5-t=p := by unfold t;omega
  unfold tableAt
  rw [a,b,run,c,show Machine.den u q scale (t+2)=scale by simp [Machine.den],
    show Machine.den u q scale (t+1)=scale by simp [Machine.den]]
  refine combine shelf (V u p) k p 9 (safe u hu p h) (limit K) _ hu hq hi hp
     (runValid V unit u q k scale K (t+1)) ?_
  intro s above
  simp [Machine.gate,limit,constrain,show p<6 by omega,show ¬s.base.lit+s.base.one≤9 by omega]
def endPrice (V : Prices) (unit scale : ℕ) (i : Fin 28) (K : Local) (a : Fin 3) (d : Fin 4) :=
  let u := Event.width a
  let q := i.val+1
  tableAt V unit u q 26 scale (K a d) 0
    (eval u 26 q d (lanes shelf unit u) (finalLane HistU16B8N1.catalogue unit)
      sharedRaw.expand (Machine.gate q (limit (K a d))) 0)

def receipts {unit scale : ℕ} (V : Prices) (safe : RoundedRates.Safe V unit) (i : Fin 28) (K : Local) (hp : 0 < unit) (hi : 0 < scale) :
    Receipts unit i (Machine.guarded i (fun a d => limit (K a d))) (endPrice V unit scale i K) where
  rows := fun a d => tableAt V unit (Event.width a) (i.val+1) 26 scale (K a d)
  start := by
    intro a d
    have hw : 0 < Event.width a := by fin_cases a <;> decide
    exact startMixed (Machine.gate (i.val+1) (limit (K a d))) hw hi
  steps := by
    intro a d p h
    have hw : Width (Event.width a) := by fin_cases a <;> unfold Width <;> decide
    exact propagate V safe 26 (K a d) hw (by omega) hi hp p h
  finish := fun _ _ => le_rfl

theorem reduced {unit scale : ℕ} (V : Prices) (safe : RoundedRates.Safe V unit) (i : Fin 28) (K : Local) (hp : 0 < unit) (hi : 0 < scale)
    (h : 3 ≤ i.val+1) :
    localCharge unit i (Machine.guarded i (fun a d => limit (K a d))) ≤ totalPrice i (endPrice V unit scale i K) :=
  (receipts V safe i K hp hi).bound hp h

#print axioms reduced
def terminalStates (V : Prices) (i : Fin 28) (scale : ℕ) (K : Fin 3 → PolicyRow) : Trio :=
  fun a => run V (2^500) (Event.width a) (i.val+1) 26 scale (K a) 7

theorem joined {V : Prices} (safe : RoundedRates.Safe V (2^500)) (i : Fin 28) (K : Fin 3 → PolicyRow)
    {scale : ℕ} (hi : 0 < scale) (h : 3 ≤ i.val+1) :
    localCharge (2^500) i (Machine.guarded i (fun a _ => limit (K a))) ≤
      RoundedRates.via (terminalStates V i scale K) i scale (RoundedRates.terminal (i.val+1)) := by
  rw [←RoundedRates.mergeAll]
  refine (reduced V safe i (fun a _ => K a) (by positivity) hi h).trans ?_
  apply le_of_eq
  apply congrArg (totalPrice i)
  funext a d
  unfold endPrice tableAt
  simp only [RoundedRates.terminalEq]
  rfl

#print axioms joined



end Forward.Limit
namespace Bulk.Capped
open Forward.RoundedRates
open GridInvoice (bill WidthPolicy Values)
def finalState (D : Books) (K : WidthPolicy) (i : Fin 28) : Trio :=
  Forward.Limit.terminalStates (quoteTable D) i (2^192) (K i)

def Accepted (D : Books) (K : WidthPolicy) (Y : Values) :=
  ∀ i : Fin 28, 4 < i.val+1 →
    (∀ s ∈ unionFine (finalState D K i), (∑ d,Forward.RoundedRates.terminal (i.val+1) d (.inl s)) ≤ Y i (.inl s)) ∧
    ∀ l ≤ i.val+1, (∑ d,Forward.RoundedRates.terminal (i.val+1) d (.inr l)) ≤ Y i (.inr l)

def line (D : Books) (K : WidthPolicy) (Y : Values) (i : Fin 28) :=
  if i.val+1 ≤ 4 then 0 else Forward.RoundedRates.account (finalState D K i) i (2^192) (Y i)

def charge (D : Books) (K : WidthPolicy) (Y : Values) :=
  37500834 / 10^9 + ∑ i, line D K Y i

theorem witness {D : Books} (ok : Correct D) {K : WidthPolicy} {Y : Values} (good : Accepted D K Y)
    (i : Fin 28) (hi : 4 < i.val+1) : Tight.Witness (2^500) i (line D K Y i) := by
  rw [line,if_neg (by omega)]
  refine ⟨Forward.Machine.guarded i (fun a _ => Forward.Limit.limit (K i a)),?_⟩
  refine (Forward.Limit.joined (Forward.RoundedRates.usable D ok) i (K i) (scale:=2^192) (by positivity) (by omega)).trans ?_
  have e : Y i = Sum.elim (fun s => Y i (.inl s)) (fun l => Y i (.inr l)) := by
    funext x
    cases x <;> rfl
  rw [e]
  exact mergeCap _ _ (good i hi).1 (good i hi).2

theorem invoice [Fact _root_.Uniform2754.WarmReplay] (now : Current) {E : LossDeck} (due : Due guide E)
    {D : Books} (ok : Correct D) {K : WidthPolicy} {Y : Values} (good : Accepted D K Y) :
    (∑ i : Fin 26,retainedAt i) ≤ charge D K Y + dutyPrice E + 123/1000 := by
  let delta := fun i => line D K Y i - PackedInvoice.reference i
  have zero : ∀ i : Fin 28,i.val+1 ≤ 4 → delta i = 0 := by
    intro i hi
    simp only [delta,line,PackedInvoice.reference,if_pos hi,sub_zero]
  have rest : ∀ i : Fin 28,4 < i.val+1 → Tight.Witness (2^500) i (groupedCaps i+delta i) := by
    intro i hi
    unfold delta PackedInvoice.reference
    rw [if_neg (by omega),add_comm (groupedCaps i),sub_add_cancel]
    exact witness ok good i hi
  refine (afterFour now due delta zero rest).trans (le_of_eq ?_)
  unfold delta charge
  rw [sum_sub_distrib,PackedInvoice.tailSum]
  ring

#print axioms invoice
theorem permitted {D : Books} {C : WarmCore.Cube} (ok : Correct D) (hc : Send.EndOK C)
    (K : WidthPolicy) : Accepted D K (GridInvoice.bill D C) := by
  intro i _
  constructor
  · intro s hs
    have good : Sound s (i.val+1) := by
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp hs
      exact Forward.Limit.runValid (quoteTable D) (2^500) (Event.width a) (i.val+1) 26 (2^192) (K i a) 7 s ha
    exact sum_le_sum fun d _ => Send.finalUpper ok.m hc (by omega) d good
  intro l hl
  exact sum_le_sum fun d _ => Send.looseUpper ok.m hc (by omega) d hl

theorem charged [Fact _root_.Uniform2754.WarmReplay] (now : Current) {E : LossDeck} (due : Due guide E)
    {D : Books} {C : WarmCore.Cube} (ok : Correct D) (hc : Send.EndOK C) (K : WidthPolicy) :
    (∑ i : Fin 26,retainedAt i) ≤ charge D K (GridInvoice.bill D C) + dutyPrice E + 123/1000 :=
  invoice now due ok (permitted ok hc K)

#print axioms charged


theorem withFinal [Fact _root_.Uniform2754.WarmReplay] (now : Current) {E : LossDeck} (due : Due guide E)
    {D : Books} (ok : Correct D) (K : WidthPolicy) :
    (∑ i : Fin 26,retainedAt i) ≤ charge D K (GridInvoice.bill D WarmCore.Cube16B8.data) +
      dutyPrice E + 123/1000 :=
  charged now due ok WarmCore.Cube16B8.valid K

#print axioms withFinal
