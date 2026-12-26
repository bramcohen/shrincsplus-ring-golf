import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Bands
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Ready
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Cash1
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Cash2
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Cash3
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Cash4
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Cash5
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Cash6
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Cash7
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Cash8
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Cash9
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Cash10
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Cash11
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Cash12
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Cash13
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Cash14
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Cash15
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


namespace Forward.RoundedRates.Direct.Inverse.Frames.AnyLoad.Small.L9
open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu.Scalar.Direct.General
set_option maxHeartbeats 250000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 100000

open EightMenu (key ordered owner8 owned)
open WarmCore.Intake.Light
open Lag.Horner.WideCohort9
set_option maxHeartbeats 450000000

theorem precheck : ∀ n : Fin 16,n ≠ 0 → Lag.Horner.Panel.L9.check n.val = true := by
  intro n
  fin_cases n
  · intro h; exact (h rfl).elim
  · exact fun _ => Lag.Horner.Panel.L9.safe1
  · exact fun _ => Lag.Horner.Panel.L9.safe2
  · exact fun _ => Lag.Horner.Panel.L9.safe3
  · exact fun _ => Lag.Horner.Panel.L9.safe4
  · exact fun _ => Lag.Horner.Panel.L9.safe5
  · exact fun _ => Lag.Horner.Panel.L9.safe6
  · exact fun _ => Lag.Horner.Panel.L9.safe7
  · exact fun _ => Lag.Horner.Panel.L9.safe8
  · exact fun _ => Lag.Horner.Panel.L9.safe9
  · exact fun _ => Lag.Horner.Panel.L9.safe10
  · exact fun _ => Lag.Horner.Panel.L9.safe11
  · exact fun _ => Lag.Horner.Panel.L9.safe12
  · exact fun _ => Lag.Horner.Panel.L9.safe13
  · exact fun _ => Lag.Horner.Panel.L9.safe14
  · exact fun _ => Lag.Horner.Panel.L9.safe15

theorem bandsReady (d : Fin 4) : certified 9 6 d (table1 d.val) (table2 d.val) := by
  intro m hm k hk j hj b hb p hp
  have hm0 : masked (maskSlot m) ∈ Bands.first d := by rwa [maskSlot_ok]
  obtain ⟨ne,hd⟩ := EightMenu.ordered (maskSlot m) d hm0
  have hd0 : Lag.Horner.Panel.L9.owner (maskSlot m).val = d.val := by
    rw [←hd]
    unfold Lag.Horner.Panel.L9.owner owner8
    split_ifs <;> rfl
  have ok := precheck (maskSlot m) ne
  simp only [Lag.Horner.Panel.L9.check,Lag.Horner.Panel.L9.audit,hd0,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  exact ok k (by omega) b (by omega) j (by omega) p (by omega)

def values (d : Fin 4) :=
  ∑ k ∈ Finset.range 10, ∑ m ∈ (Finset.range 16).filter (owned d.val), frozen m k

theorem selectedCash (d : Fin 4) (m k : ℕ) (hm : m ∈ (Finset.range 16).filter (owned d.val))
    (hk : k < 10) : compute d k m ≤ frozen m k := by
  obtain ⟨lt,pos⟩ := mem_filter.mp hm
  rw [mem_range] at lt
  have h : 1 ≤ m := pos.1
  have chosen : ∀ x : Fin 16,∀ a : Fin 4,owned a.val x.val → a = selector x.val := by
    decide +kernel
  have he : d = selector m := chosen ⟨m,lt⟩ d pos
  rw [he]
  apply le_of_eq
  interval_cases m
  · exact cash1 k hk
  · exact cash2 k hk
  · exact cash3 k hk
  · exact cash4 k hk
  · exact cash5 k hk
  · exact cash6 k hk
  · exact cash7 k hk
  · exact cash8 k hk
  · exact cash9 k hk
  · exact cash10 k hk
  · exact cash11 k hk
  · exact cash12 k hk
  · exact cash13 k hk
  · exact cash14 k hk
  · exact cash15 k hk

theorem totals (d : Fin 4) :
    total menu.q 6 (income WarmLoad9.book width9) (discarded WarmLoad9.book width9) (table1 d.val) (table2 d.val) menu.tariff d ≤ values d := by
  rw [menu.totalEq,←suppliedEq]
  calc
    _ ≤ ∑ k ∈ Finset.range 10,∑ m ∈ (Finset.range 16).filter (owned d.val),frozen m k := by
        apply sum_le_sum
        intro k hk
        apply sum_le_sum
        intro m hm
        exact selectedCash d m k hm (mem_range.mp hk)
    _ = _ := rfl

theorem load9 : Tight.Witness (2^500) 8 (929459554/10^9) :=
  loadVia WarmLoad9.book width9 6 (fun d => table1 d.val) (fun d => table2 d.val)
    (fun d => ready1 d.val) (fun d => ready2 d.val)
    (by decide) (by decide) (by decide)
    (fun _ => menu.tariff) (menu.permit menuOk pricesOk) bandsReady values _ totals (by decide +kernel)

#print axioms load9
