import LateDirectLevelTests
import LateDirectLevelData

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Invoice.Scale
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.Moments
open _root_.Uniform2754.LateProduct.Fast.Bank.Run.Span
set_option maxRecDepth 65000
set_option maxHeartbeats 350000000
set_option Elab.async false

theorem check32 : Rows.Bound 32 (terminalLevels.read 32) := by
  apply early_audit (p:=32) (U:=terminalLevels) pair33 rfl
  decide +kernel

theorem check33 : Rows.Bound 33 (terminalLevels.read 33) := by
  apply early_audit (p:=33) (U:=terminalLevels) pair34 rfl
  decide +kernel

theorem check34 : Rows.Bound 34 (terminalLevels.read 34) := by
  apply early_audit (p:=34) (U:=terminalLevels) pair35 rfl
  decide +kernel

theorem check35 : Rows.Bound 35 (terminalLevels.read 35) := by
  apply early_audit (p:=35) (U:=terminalLevels) pair36 rfl
  decide +kernel

theorem check36 : Rows.Bound 36 (terminalLevels.read 36) := by
  apply middle_audit (p:=36) (U:=terminalLevels) pair37 rfl
  decide +kernel

theorem check37 : Rows.Bound 37 (terminalLevels.read 37) := by
  apply middle_audit (p:=37) (U:=terminalLevels) pair38 rfl
  decide +kernel

theorem check38 : Rows.Bound 38 (terminalLevels.read 38) := by
  apply middle_audit (p:=38) (U:=terminalLevels) pair39 rfl
  decide +kernel

theorem check39 : Rows.Bound 39 (terminalLevels.read 39) := by
  apply middle_audit (p:=39) (U:=terminalLevels) pair40 rfl
  decide +kernel

theorem check40 : Rows.Bound 40 (terminalLevels.read 40) := by
  apply final_audit (p:=40) (U:=terminalLevels) chart41 rfl
  decide +kernel

theorem check41 : Rows.Bound 41 (terminalLevels.read 41) := by
  apply final_audit (p:=41) (U:=terminalLevels) chart42 rfl
  decide +kernel

theorem check42 : Rows.Bound 42 (terminalLevels.read 42) := by
  apply final_audit (p:=42) (U:=terminalLevels) chart43 rfl
  decide +kernel

theorem check43 : Rows.Bound 43 (terminalLevels.read 43) := by
  apply final_audit (p:=43) (U:=terminalLevels) chart44 rfl
  decide +kernel

theorem checked (p : Fin 44) (lo : 32 ≤ p.val) :
    Rows.Bound p (terminalLevels.read p.val) := by
  have top := p.isLt
  have cases : p = 32 ∨ p = 33 ∨ p = 34 ∨ p = 35 ∨ p = 36 ∨ p = 37 ∨ p = 38 ∨ p = 39 ∨ p = 40 ∨ p = 41 ∨ p = 42 ∨ p = 43 := by
    simp only [Fin.ext_iff]
    norm_num
    omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43

end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Invoice.Scale
