import SignLogRingTwinCopy2752
import SignLogRingClear2752

/-! Use a single paired descent for both the pricing and the data at
menu clear. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

open Alias29.U2752.SignerLog.Scan.TargetStages (metadata_run)
open Alias29.U2752.SignerLog.Scan (Seeded)
open Stores.RingMeta (SameInputs)
open LogCharge (AtClear after_rows blocks_price)
attribute [local irreducible] price

structure Entry (d : ℕ) (s : MachineState) : Prop where
  pc : s.pc = 0x69cc
  state : s.getReg .x2 = 0x18d0
  height : (s.getMem 4376).toNat = d
  caps : Caps s

structure Cleared (h : Hash) (d : ℕ) (s t u v : MachineState) : Prop where
  left : Charge h s u (price d 44) 32853187
  right : Charge h t v (price d 44) 32853187
  l : AtClear d s u
  r : AtClear d t v
  copied : ∃ x y, Copied d x y u v

theorem clear (h : Hash) {entry : MachineState} (l : Entry d s) (r : Entry d t)
    (lo : 4 ≤ d) (hi : d ≤ 6) (eq : SameInputs s t) (guard : t.getByte 5166 = s.getByte 5166)
    (seed : Seeded entry s) (other : Seeded entry t) (legal : Legal d s) :
    ∃ u v, Cleared h d s t u v := by
  obtain ⟨a,i,first⟩ := metadata_run l.pc h
  obtain ⟨b,j,second⟩ := metadata_run r.pc h
  have start := LogCharge.initial first.data l.state l.height lo hi
  have next := LogCharge.initial second.data r.state r.height lo hi
  have common := Common.start eq guard seed other first.data second.data
  obtain ⟨x,y,rows⟩ := descend h 44 (by decide) start next first.data.entry second.data.entry
    common (fun ne => (ne rfl).elim)
  have left := rows.left
  have right := rows.right
  rw [blocks_price first.data l.caps 44 le_rfl] at left right
  obtain ⟨u,lu,cu,ou⟩ := after_rows h lo hi first left rows.pc rows.l rows.frame
  obtain ⟨v,rv,cv,ov⟩ := after_rows h lo hi second right rows.other rows.r rows.frame'
  have ok := coverage legal hi l.caps first.data
  exact ⟨u,v,lu,rv,cu,cv,x,y,rows.copied ok ou ov⟩

#print axioms clear
end Alias29.U2752.Signer.Scan.RingRows.Twin
