import SignLogRingTwinColumns2752

/-! Both row entries use only the low seven bytes of the metadata
record and the one guard byte. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

open LogCharge (setup_exact Tags siblingTag guardTag)

theorem half_bytes {x y : Word} (eq : ∀ i, i < 7 → extractByte x i = extractByte y i)
    (k : ℕ) (hk : k < 2) : extractHalfword x k = extractHalfword y k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := congrArg (fun b : BitVec 8 => b.getLsbD (i%8)) (eq (2*k+i/8) (by omega))
  have small : i%8 < 8 := by omega
  simp only [extractHalfword,extractByte,BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight,hi,small,decide_true,Bool.true_and] at h ⊢
  rw [show k*16+i = (2*k+i/8)*8+i%8 by omega]
  exact h

theorem Common.bytes (eq : Common s t) (hj : j ≤ 45) (k : ℕ) (hk : k < 7) :
    extractByte (t.getMem (addr j)) k = extractByte (s.getMem (addr j)) k :=
  eq.rows j (by omega) k hk

theorem Common.degree_eq (eq : Common s t) (hj : j ≤ 45) : degree t j = degree s j := by
  rw [degree,degree,eq.bytes hj 5 (by decide)]

theorem Common.want (eq : Common s t) (hj : j ≤ 45) : siblingTag t j = siblingTag s j := by
  rw [siblingTag,siblingTag,half_bytes (eq.bytes hj) 1 (by decide),eq.bytes hj 6 (by decide)]

theorem Common.guard_eq (eq : Common s t) (hj : j ≤ 45) : guardTag t j = guardTag s j := by
  rw [guardTag,guardTag,half_bytes (eq.bytes hj) 0 (by decide),eq.guard]

def ReadyPair (d j : ℕ) (s t : MachineState) :=
  j ≠ 45 → t.getReg .x3 = s.getReg .x3 ∧ BufferEq (w (buffer (j+1))) (width d (j+1)) s t

theorem align (eq : Common s t) (hj : j ≤ 45) (ready : ReadyPair d j s t)
    (a : Tags j s u) (b : Tags j t v) (l : u.mem = s.mem) (r : v.mem = t.mem) :
    Aligned d j u v := by
  refine ⟨eq.move (fun x _ => congrFun l x) (fun x _ => congrFun r x),
    b.want.trans ((eq.want hj).trans a.want.symm),?_,?_⟩
  · rw [a.guard,b.guard,eq.guard_eq hj]
  · intro zero
    obtain ⟨rad,data⟩ := ready (fun last => a.seed last zero)
    exact ⟨b.radix.trans (rad.trans a.radix.symm),
      data.move (kept l r) (buffer_ok _) (width_max _ _)⟩

theorem swap_radix (x : s.pc = pc 209) (run : Steps image s 9 9 t) :
    t.getReg .x3 = s.getReg .x3 := by
  have a := symRun_sound swap (here 209 9 (by decide)) s x True.intro
  have endAt : t = swap.res.toState s := Row2.LogCharge.same_end run a
  rw [endAt]
  rfl

#print axioms half_bytes
#print axioms Common.bytes
#print axioms Common.degree_eq
#print axioms Common.want
#print axioms Common.guard_eq
#print axioms align
#print axioms swap_radix
end Alias29.U2752.Signer.Scan.RingRows.Twin
