import SignPackValue
import Wire2752Sig

/-! Relate the 180 actual caller parameters to the wire layout. At each
digit the product bound for the full layout also bounds the intermediate
accumulator. No machine return or carry hypothesis is needed. -/
namespace Alias29.U2752.Signer.PackValid
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PackValue
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 25000

def Valid (m : Memory) (k : Fin 4) : Prop :=
  ∀ i, i < 180 →
    (triple m i).toNat < 2^((Wire.layout k).getD i (0,0)).1 * ((Wire.layout k).getD i (0,0)).2

/-- Includes the 92-bit salt and the 121-bit ring guard with radix 135. -/
theorem commonLayout : ∀ k : Fin 4, ∀ i : Fin 144,
    (Wire.layout k).getD i.val (0,0) = ((PackCommon.site i.val).width,
      (PackCommon.site i.val).radix) := by decide +kernel

/-- The first path call reads the last field. The verifier row contains
the same radix, including the modulus-131 case with radix 65,537. -/
theorem pathLayout : ∀ k : Fin 4, ∀ j : Fin 36,
    (Wire.layout k).getD (144+j.val) (0,0) =
      (104,(PackPrefix.radices k).getD (35-j.val) 0) := by decide +kernel

theorem guards (k : Fin 4) :
    (Wire.layout k).getD 1 (0,0) = (121,135) ∧ Verifier.pathRadix 131 = 65537 :=
  ⟨by rfl,Verifier.last_group.1⟩

def Allowed (m : Memory) : List Nat → Prop
  | [] => True
  | r::rs => (triple m (144+rs.length)).toNat / 2^104 < r ∧ Allowed m rs

variable {s : MachineState} {m : Memory} {v : Value} {k : Fin 4} {i p w r : Nat}

theorem Valid.commonDigit (h : Valid m k) (hi : i < 144) :
    (triple m i).toNat / 2^(PackCommon.site i).width < (PackCommon.site i).radix := by
  have bound := h i (by omega)
  have eq := commonLayout k ⟨i,hi⟩
  dsimp only at eq
  rw [eq, Nat.mul_comm] at bound
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr bound

private theorem byIndex (rs : List Nat)
    (b : ∀ i, i < rs.length →
      (triple m (144+i)).toNat / 2^104 < rs.getD (rs.length-1-i) 0) : Allowed m rs := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    simp only [List.length_cons] at b
    constructor
    · have head := b rs.length (by omega)
      rw [show rs.length+1-1-rs.length = 0 by omega] at head
      exact head
    · apply ih
      intro i hi
      have tail := b i (by omega)
      rw [show rs.length+1-1-i = rs.length-1-i+1 by omega] at tail
      exact tail

theorem Valid.path (h : Valid m k) : Allowed m (PackPrefix.radices k) := by
  apply byIndex
  intro i hi
  rw [PackPrefix.length_radices] at hi ⊢
  have bound := h (144+i) (by omega)
  have eq := pathLayout k ⟨i,hi⟩
  dsimp only at eq
  rw [eq, Nat.mul_comm] at bound
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < (2 : Nat)^104)).mpr bound

theorem paths_limit (rs : List Nat) (a : Allowed m rs) (v : Value) :
    v.limit ≤ (paths m rs v).limit := by
  induction rs generalizing v with
  | nil => exact le_rfl
  | cons r rs ih =>
    rw [Allowed] at a
    rw [paths]
    exact le_trans (Nat.le_mul_of_pos_right v.limit (by have := a.1; omega : 0 < r))
      (ih a.2 (push m (144+rs.length) 104 (17288+104*rs.length) r v))

theorem common_limit {i j : Nat} (le : i ≤ j) (hi : j ≤ 144) :
    (common m v i).limit ≤ (common m v j).limit := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq]
    refine le_trans (ih (by omega) (by omega)) ?_
    rw [common]
    exact Nat.le_mul_of_pos_right _ (PackCommon.valid (143-j) (by omega)).2.2.1

theorem digit (pc : s.pc = 0x68e4) (state : Holds m s.mem v)
    (hi : i < 180) (src : s.getReg .x3 = addr i) (width : (s.getReg .x6).toNat = w)
    (lim : w < 128) (skip : w ≠ 64) (pos : (s.getReg .x4).toNat = p+w)
    (lo : 640 ≤ p) (up : p ≤ 21032) (base : s.getReg .x5 = 0x72000)
    (stop : s.getReg .x8 = 0x720d0) (link : (s.getReg .x31).toNat % 2 = 0)
    (radix : (s.getReg .x7).toNat = r) (fit : (triple m i).toNat / 2^w < r)
    (cap : v.limit * r ≤ 2^(8*203)) :
    ∃ t d c, Steps image s d c t ∧ d ≤ c ∧ c ≤ 432 ∧ PackDigit.Return s t w p ∧
      Holds m t.mem (push m i w p r v) := by
  have room : PackDigit.room s := by
    rw [PackDigit.room,src,addr,bv_ofNat_toNat_of_lt (by omega)]
    omega
  have input := state.input hi src
  have digitOK : (PackDigit.field s).toNat / 2^w < (s.getReg .x7).toNat := by
    rw [input,radix]
    exact fit
  have noCarry : PackDigit.nextHigh s w < 2^(64*26) := by
    rw [PackDigit.nextHigh,radix,input,show PackHorner.high s = v.high from state.highValue]
    have le := Nat.mul_le_mul_right r (Nat.succ_le_of_lt state.fits)
    rw [Nat.succ_mul] at le
    exact lt_of_lt_of_le (Nat.add_lt_add_left fit _) (le.trans (cap.trans (by decide)))
  obtain ⟨t,run,ret⟩ :=
    PackDigit.success pc room width lim skip pos lo up base stop link digitOK noCarry
  have := PackDigit.cost_le w p
  exact ⟨_,_,_,run,by omega,by omega,ret,state.advance hi src lim lo up radix ret⟩

end Alias29.U2752.Signer.PackValid
