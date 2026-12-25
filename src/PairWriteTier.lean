import PairWriteSpan
import Uniform2752ScreenCensus

/-! Apply the writer to the active pair prefix of a 2,752-byte row.
The caller provides completed endpoints in the dense bank, their
high bits in x24, the tree word in x14 and the unrolled code.
There is no premise about the contents of the destination slots. -/

namespace Alias29.U2752.PairWrite
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen (layer)
open Uniform2753.CountScreen (Row)
set_option autoImplicit false

/-- A tier can use the ordinary endpoints plus zero, four or six
absorbing endpoints. Each previous pair of absorbing endpoints
contributes one extra template. -/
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

/-- Write the active prefix from scratch, including the five setup
instructions. Exit at the next instruction, without a jump or HASH. -/
theorem build (hc : CodeAt im s.pc (program l i)) (input : Bank s tree xs (need l i)) :
    ∃ t, Steps im s (cycles l i) (cycles l i) t ∧
      Prefix t tree xs l i ∧ Frame s t 0 (slots l i) ∧ t.pc = bump s.pc (cycles l i) := by
  obtain ⟨count, cap, enough, bill⟩ := active l i
  obtain ⟨init, tail⟩ := splitCode hc
  obtain ⟨u, start, frame, cur, pc⟩ := boot init
  have hu : Cursor u (used (oddRow l) 0) 0 := by simpa [used] using cur
  change CodeAt im (bump s.pc 5) _ at tail
  rw [← pc] at tail
  obtain ⟨t, rest, out⟩ := span tail (frame.bank (by decide) input cap) cap
    (by rwa [Nat.zero_add]) (by rw [Nat.zero_add, enough]) hu
  have fr := out.frame
  rw [Nat.zero_add] at fr
  rw [program, List.length_append, show setup.length = 5 by rfl] at bill
  rw [← bill]
  refine ⟨t, start.trans rest, ?_, frame.join fr le_rfl (Nat.zero_le _), ?_⟩
  · exact fun p hp => out.written p (Nat.zero_le _) (by omega)
  · rw [out.pc, pc, bump_add]

/-- At a later tier the caller may retain the prefix and execute
only the new slots. Supply the cursor at the first new slot, including
the shifted mask of the extended bank. This includes the empty span. -/
theorem extend (ord : Row.delay i.val ≤ Row.delay j.val)
    (hc : CodeAt im s.pc (blocks (oddRow l) (slots l i) (Row.delay j.val - Row.delay i.val)))
    (input : Bank s tree xs (need l j)) (prev : Prefix s tree xs l i)
    (cur : Cursor s (need l i) (slots l i)) :
    let cost := 15 * (Row.delay j.val - Row.delay i.val)
    ∃ t, Steps im s cost cost t ∧ Prefix t tree xs l j ∧ Frame s t (slots l i) (slots l j) ∧
      t.pc = bump s.pc cost := by
  obtain ⟨count, cap, enough, _⟩ := active l j
  have eq : slots l i + (Row.delay j.val - Row.delay i.val) = slots l j := by
    unfold slots
    omega
  rw [← (active l i).2.2.1] at cur
  obtain ⟨t, run, out⟩ := span hc input cap (by rwa [eq]) (by rw [eq, enough]) cur
  have bill : (blocks (oddRow l) (slots l i) (Row.delay j.val - Row.delay i.val)).length =
      15 * (Row.delay j.val - Row.delay i.val) := by
    rw [price]
    have skip : ¬(oddRow l ∧ slots l i ≤ 6 ∧
        6 < slots l i + (Row.delay j.val - Row.delay i.val)) := by
      rcases shape l with ⟨_, p, h⟩ | ⟨_, p, h⟩ <;> simp [slots, p, h]
      omega
    rw [if_neg skip, Nat.sub_zero]
  have fr := out.frame
  rw [eq] at fr
  intro cost
  refine ⟨t, by rwa [bill] at run, ?_, fr, out.pc.trans (congrArg (bump s.pc) bill)⟩
  intro k hk
  by_cases old : k < slots l i
  · exact fr.earlier count old (prev k old) (by omega)
  · exact out.written k (by omega) (by omega)

/-- Slot 6 in an odd row ends with zero, even if endpoint 13 is
already present. Slot 7 starts with that very endpoint. -/
theorem odd_boundary (out : Prefix s tree xs l i) (odd : oddRow l = true) :
    Stored s 6 tree (xs 12) 0 ∧
      (0 < Row.delay i.val → Stored s 7 tree (xs 13) (xs 14)) := by
  have n : (layer l.val).pairs = 7 := by
    rcases shape l with ⟨_, _, no⟩ | ⟨_, h, _⟩
    · simp [odd] at no
    · exact h
  unfold Prefix at out
  rw [odd] at out
  exact ⟨out 6 (by unfold slots; omega), fun h => out 7 (by unfold slots; omega)⟩

#print axioms active
#print axioms boot
#print axioms build
#print axioms extend
#print axioms odd_boundary
end Alias29.U2752.PairWrite
