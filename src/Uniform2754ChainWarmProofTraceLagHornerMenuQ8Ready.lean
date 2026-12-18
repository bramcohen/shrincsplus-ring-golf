import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Groups
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Guards
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8AllSafe
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Total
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


namespace EightMenu
open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu.Scalar.Direct.General
set_option maxHeartbeats 250000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 100000

open WarmCore.Intake.Light
open WarmCore.Intake.Light.Lag.Horner.WideCohort8
open Lag.Horner.Panel (check8 audit8)

theorem precheck : ∀ n : Fin 16,n ≠ 0 → check8 n.val = true := by
  intro n
  fin_cases n
  · intro h; exact (h rfl).elim
  · exact fun _ => Lag.Horner.Panel.safe1
  · exact fun _ => Lag.Horner.Panel.safe2
  · exact fun _ => Lag.Horner.Panel.safe3
  · exact fun _ => Lag.Horner.Panel.safe4
  · exact fun _ => Lag.Horner.Panel.safe5
  · exact fun _ => Lag.Horner.Panel.safe6
  · exact fun _ => Lag.Horner.Panel.safe7
  · exact fun _ => Lag.Horner.Panel.safe8
  · exact fun _ => Lag.Horner.Panel.safe9
  · exact fun _ => Lag.Horner.Panel.safe10
  · exact fun _ => Lag.Horner.Panel.safe11
  · exact fun _ => Lag.Horner.Panel.safe12
  · exact fun _ => Lag.Horner.Panel.safe13
  · exact fun _ => Lag.Horner.Panel.safe14
  · exact fun _ => Lag.Horner.Panel.safe15

theorem bandsReady (d : Fin 4) : checkedBills d (table1 d.val) (table2 d.val) := by
  intro m hm k hk j hj b hb p hp
  have hm0 : masked (maskSlot m) ∈ Bands.first d := by rwa [maskSlot_ok]
  obtain ⟨ne,hd⟩ := ordered (maskSlot m) d hm0
  have hd0 : Lag.Horner.Panel.owner8 (maskSlot m).val = d.val := by
    rw [←hd]
    unfold Lag.Horner.Panel.owner8 owner8
    split_ifs <;> rfl
  have ok := precheck (maskSlot m) ne
  simp only [Lag.Horner.Panel.check8,Lag.Horner.Panel.audit8,hd0,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  exact ok k (by omega) b (by omega) j (by omega) p (by omega)

theorem menusReady : Good :=
  ⟨frontMenu,fun v n hn => backMenu v _ (validCap n hn)⟩

#print axioms bandsReady
#print axioms menusReady
