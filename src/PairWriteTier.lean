import PairWriteSpan
import Uniform2752ScreenCensus
namespace Alias29.U2752.PairWrite
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen (layer)
open Uniform2753.CountScreen (Row)
set_option autoImplicit false
def need (l : Fin 4) (i : Fin 9) := (layer l.val).plain + 2 * Row.delay i.val
def slots (l : Fin 4) (i : Fin 9) := (layer l.val).pairs + Row.delay i.val
def oddRow (l : Fin 4) := decide ((layer l.val).plain = 13)
def program (l : Fin 4) (i : Fin 9) := setup ++ blocks (oddRow l) 0 (slots l i)
def cycles (l : Fin 4) (i : Fin 9) := (if oddRow l then 108 else 95) + 15 * Row.delay i.val
def Prefix (s : MachineState) (tree : Nat) (xs : Ends) (l : Fin 4) (i : Fin 9) :=
 ∀ p < slots l i, Filled s tree xs (oddRow l) p
theorem shape (l : Fin 4) :
  ((layer l.val).plain = 12 ∧ (layer l.val).pairs = 6 ∧ oddRow l = false) ∨
  ((layer l.val).plain = 13 ∧ (layer l.val).pairs = 7 ∧ oddRow l = true) := by
 fin_cases l <;> decide +kernel
theorem active (l : Fin 4) (i : Fin 9) :
  slots l i ≤ 10 ∧ need l i ≤ 20 ∧ used (oddRow l) (slots l i) = need l i ∧
   (program l i).length = cycles l i := by
 have hd : Row.delay i.val ≤ 3 := by unfold Row.delay; split_ifs <;> omega
 rw [program, List.length_append, price, show setup.length = 5 by rfl]
 rcases shape l with ⟨h, p, odd⟩ | ⟨h, p, odd⟩ <;>
  simp [slots, need, used, cycles, h, p, odd] <;> (try split_ifs) <;> omega
variable {im : Image} {s : MachineState} {xs : Ends} {tree : Nat} {l : Fin 4} {i j : Fin 9}
theorem boot (hc : CodeAt im s.pc setup) :
  ∃ u, Steps im s 5 5 u ∧ Frame s u 0 0 ∧ Cursor u 0 0 ∧ u.pc = bump s.pc 5 := by
 have run := symRun_reloc initRun rfl hc s rfl True.intro
 rw [show initRun.res.pc.eval s = 0x1000#64 + 20#64 by rfl, bv_reloc_pc0] at run
 refine ⟨_, run, ⟨SymState.regsPreserved rfl s _, fun _ _ => rfl⟩,
  ⟨rfl, rfl, ?_⟩, rfl⟩
 rw [pow_zero, Nat.div_one]
 rfl
#print axioms active
#print axioms boot
end Alias29.U2752.PairWrite
