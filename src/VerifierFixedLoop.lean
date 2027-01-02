import VerifierFixedCost
import Wire2752HighStride

/-! Execute the 143 fixed fields, preserving the earlier output records
and the memory outside both write regions. -/
namespace Alias29.U2752.Verifier.FixedLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Combine (slot fixedWidth)
open FirstDivide (Active nextIndex instructions cycles)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 25000

/-- The 143 records occupy [0x2000,0x31e0). The high-strip scratch
region occupies [0x6000,0x60cc). All addresses in bytes. -/
def Frame (s t : MachineState) :=
  ∀ p : Word, (p.toNat < 0x2000 ∨ 0x31e0 ≤ p.toNat) →
    (p.toNat < 0x6000 ∨ 0x60cc ≤ p.toNat) → t.getMem p = s.getMem p

variable {s t u : MachineState} {input : ShrincsGolf.Input size .verify}
  {b : Bytes 2752} {i j m : Nat}

theorem Output.keep (a : Output s b j) (lt : j < i) (live : i < 143)
    (store : Saved s t i) : Output t b j := by
  have addr := address j (lt.trans live)
  have kept (off : Word) (bound : off.toNat ≤ 24) :
      t.getMem (slot 0x2000 j + off) = s.getMem (slot 0x2000 j + off) := by
    have eq : (slot 0x2000 j + off).toNat = 0x2000 + 32*j + off.toNat := by
      rw [BitVec.toNat_add, addr, Nat.mod_eq_of_lt (by omega)]
    exact store _ (by omega) (by omega)
  have low := kept 0 (by decide)
  rw [add_zero] at low
  rw [Output, Combine.record, low, kept 8 (by decide), kept 16 (by decide),
    kept 24 (by decide)]
  exact a

theorem Frame.step (f : Frame s t) (live : i < 143) (store : Saved t u i) : Frame s u :=
  fun p lo hi => (store p (by omega) hi).trans (f p lo hi)

/-- Prefix number n has completed slots 0 through n-1. Each stored
record survives all later iterations. -/
theorem walk (a : Cursor s input 0 50) (n : Nat) (limit : n ≤ 143) :
    ∃ t m j c, Steps image s j c t ∧ Cursor t input n m ∧
      (∀ i, i < n → Output t input.2.2 i) ∧ Frame s t ∧ Within input.2.2 n m j c ∧
      (0 < n → (t.getReg .x26 = 0 ↔ dividend input.2.2 n = 0)) := by
  induction n with
  | zero =>
    exact ⟨s, 50, 0, 0, .refl _, a, fun _ h => False.elim (by omega),
      fun _ _ _ => rfl, initial _, fun h => False.elim (by omega)⟩
  | succ n ih =>
    have live : n < 143 := limit
    obtain ⟨t,m,j,c,trace,atField,prior,frame,paid,_⟩ := ih live.le
    obtain ⟨u,step,next,record,saved,zero⟩ := atField.step live
    refine ⟨u,_,_,_,trace.trans step,next,?_,frame.step live saved,paid.advance live,
      fun _ => zero⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
    · exact (prior i lt).keep lt live saved
    · exact record

/-- Concrete interface to the dispatch at PC 6192. The value of the
remaining dividend has the wire stride at field 144 in any profile. -/
theorem Cursor.exit (a : Cursor t input 143 m) (k : Fin 4) :
    t.pc = 6192 ∧ Descriptors.Tables t ∧ readBuffer t 80 2752 = input.2.2 ∧
    Active t m (input.2.2.toNat / 256^2549 / Wire.highStart (Wire.layout k) 144) ∧
    t.getReg .x12 = slot descriptors 143 := by
  refine ⟨a.pc, a.tables, ?_, ?_, a.descriptor⟩
  · rw [← a.inputs]; rfl
  · have prod : Wire.highStart (Wire.layout k) 144 = stride 143 * 1 :=
      Wire.highStart_path k 0
    rw [prod, Nat.mul_one]
    exact a.active

/-- From the division entry before the first record to the last
BLTU's fall-through. The entire loop contains no HASH instructions. -/
theorem run (a : Cursor s input 0 50) :
    ∃ t m j c, Steps image s j c t ∧ Cursor t input 143 m ∧
      (∀ i : Fin 143, Output t input.2.2 i.val) ∧ Frame s t ∧
      m ≤ 18 ∧ j ≤ 51880 ∧ c ≤ 82480 ∧
      (t.getReg .x26 = 0 ↔ dividend input.2.2 143 = 0) := by
  obtain ⟨t,m,j,c,steps,out,records,keep,paid,zero⟩ := walk a 143 le_rfl
  obtain ⟨top,count,price⟩ := paid.bound
  exact ⟨t,m,j,c,steps,out,fun i => records i i.isLt,keep,top,count,price,zero (by decide)⟩

end Alias29.U2752.Verifier.FixedLoop
