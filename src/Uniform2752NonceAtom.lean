import Uniform2752NoncePairs
import SignLogOwnerDecoder2752

/-! Exact counting bound for the live menu label. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000

open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (menuDec)
abbrev Word := BitVec 256
abbrev Alphabet := Fin (131 * 2^121)
abbrev Spare := Fin (2^7) × Fin ((2^64+130)/131) × Fin (2^64)

def middle (a : Word) := (a.extractLsb' 128 64).toNat

def project (a : Word) : Alphabet :=
  ⟨a.toNat % 2^121 + middle a % 131 * 2^121, by omega⟩

def spare (a : Word) : Spare :=
  (⟨(a.toNat % 2^128) / 2^121,by omega⟩,
   ⟨middle a / 131,by have : middle a < 2^64 := BitVec.isLt _; omega⟩,
   ⟨a.toNat / 2^192,by have := a.isLt; omega⟩)

theorem identify {a b : Word} (h : project a = project b) (e : spare a = spare b) :
    a = b := by
  have join {x y n : ℕ} (lo : x % n = y % n) (hi : x / n = y / n) : x = y := by
    calc
      x = x % n + n * (x / n) := (Nat.mod_add_div x n).symm
      _ = y % n + n * (y / n) := by rw [lo,hi]
      _ = y := Nat.mod_add_div y n
  have hv := congrArg (fun s : Spare => s.1.val) e
  have ht := congrArg (fun s : Spare => s.2.1.val) e
  have hw := congrArg (fun s : Spare => s.2.2.val) e
  have low := congrArg (fun s : Alphabet => s.val % 2^121) h
  have rem := congrArg (fun s : Alphabet => s.val / 2^121) h
  simp only [project,Nat.add_mul_mod_self_right,Nat.mod_mod] at low
  have pos : 0 < (2:ℕ)^121 := by decide
  simp only [project,Nat.add_mul_div_right _ _ pos,
    Nat.div_eq_of_lt (Nat.mod_lt _ pos),Nat.zero_add] at rem
  have mid : middle a = middle b := join rem ht
  simp only [middle,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] at mid
  apply BitVec.eq_of_toNat_eq
  apply join (n := 2^128)
  · apply join (n := 2^121) _ hv
    rw [show (2:ℕ)^128 = 2^121 * 2^7 from rfl,Nat.mod_mul_right_mod,Nat.mod_mul_right_mod]
    exact low
  · apply join mid
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
    exact hw

theorem physical (a : Word) : (project a).val = (menuDec a).val := rfl

theorem preimage (s : Finset Alphabet) :
    (univ.filter (fun a : Word => project a ∈ s)).card ≤ s.card * Fintype.card Spare := by
  rw [← card_univ (α := Spare),← card_product]
  apply card_le_card_of_injOn (fun a => (project a,spare a))
  · intro a ha
    exact mem_product.mpr ⟨(mem_filter.mp ha).2,mem_univ _⟩
  · intro a _ b _ eq
    exact identify (congrArg Prod.fst eq) (congrArg Prod.snd eq)

theorem single (y : Alphabet) :
    (univ.filter (fun a : Word => project a = y)).card ≤ Fintype.card Spare := by
  simpa using preimage {y}

def atom : ℝ := (Fintype.card Spare : ℝ) / Fintype.card Word

theorem atomBounds :
    atom ≤ 63/64 * fee ∧ (Fintype.card Alphabet : ℝ) * atom ≤ 1 + 1/2^56 := by
  norm_num [atom,fee,Alphabet,Spare,Word,Fintype.card_prod,Fintype.card_bitVec]

theorem atomFee : atom ≤ fee :=
  atomBounds.1.trans (by unfold fee; norm_num)

theorem wordMass (s : Finset Alphabet) :
    ((univ.filter (fun a : Word => project a ∈ s)).card : ℝ) ≤
      Fintype.card Word * (s.card * atom) := by
  have pos : (Fintype.card Word : ℝ) ≠ 0 := by norm_num [Word,Fintype.card_bitVec]
  refine (Nat.cast_le.mpr (preimage s)).trans ?_
  rw [Nat.cast_mul,atom]
  field_simp
  <;> exact le_rfl

#print axioms identify
#print axioms physical
#print axioms preimage
#print axioms single
#print axioms atomBounds
#print axioms atomFee
#print axioms wordMass
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
