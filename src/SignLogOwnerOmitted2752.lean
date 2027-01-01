import SignOwnerRanges

/-! In the normalized owner the earlier tree marks, nonces and
leaf fields can be zero. Transfer their bounds without equating the
two signatures or requiring a walk to the normalized owner. -/
namespace Alias29.U2752.Signer.Scan.OwnerFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open OwnerCodec (tip)
open PackValue (triple addr)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1400000

def Omitted (s : MachineState) : Prop :=
  ∀ x : Word, 0x70678 ≤ x.toNat → x.toNat < 0x70d80 → s.getMem x = 0

variable {s t : MachineState} {v w : ℕ → ℕ} {r j : ℕ} {ps qs : Lower.Pairs}
    {a b : BitVec 256}

theorem Omitted.transfer (zero : Omitted s)
    (keep : ∀ x : Word, 0x70678 ≤ x.toNat → x.toNat < 0x70d80 →
      t.getMem x = s.getMem x) : Omitted t :=
  fun x lo hi => (keep x lo hi).trans (zero x lo hi)

theorem Omitted.field (zero : Omitted s) {i : ℕ} (lo : 69 ≤ i) (hi : i < 144) :
    (triple s.mem i).toNat = 0 := by
  have pos : (addr i).toNat = 0x70000 + 24*i := by
    rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have clear (k : Word) (hk : k.toNat ≤ 16) : s.mem (addr i+k) = 0 := by
    apply zero
    all_goals rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]; omega
  have low := clear 0 (by decide)
  rw [show addr i + 0 = addr i from BitVec.add_zero _] at low
  rw [triple,clear 16 (by decide),clear 8 (by decide),low]
  rfl

theorem Ranges.lower (ok : Ranges v) (le : ∀ i, i < 144 → w i ≤ v i) : Ranges w :=
  ⟨lt_of_le_of_lt (le 0 (by decide)) ok.salt,
   lt_of_le_of_lt (le 1 (by decide)) ok.guard,
   fun i => lt_of_le_of_lt (le (2+i.val) (by omega)) (ok.marks i),
   lt_of_le_of_lt (le 133 (by decide)) ok.lastTip,
   fun i => lt_of_le_of_lt (le (134+i.val) (by omega)) (ok.leafNonce i),
   lt_of_le_of_lt (le 138 (by decide)) ok.ringNonce,
   lt_of_le_of_lt (le 139 (by decide)) ok.top,
   fun i => lt_of_le_of_lt (le (140+i.val) (by omega)) (ok.leaf i)⟩

private theorem default_le (o : Option (BitVec 192)) (x y : BitVec 192)
    (hx : x.toNat = 0) : (o.getD x).toNat ≤ (o.getD y).toNat := by
  cases o with
  | some z => exact Nat.le_refl z.toNat
  | none => exact hx.le.trans (Nat.zero_le y.toNat)

private theorem present_le (o : Option (BitVec 192)) (x y : BitVec 192)
    (ho : o.isSome = true) : (o.getD x).toNat ≤ (o.getD y).toNat := by
  cases o with
  | some z => exact Nat.le_refl z.toNat
  | none => contradiction

theorem Omitted.ranges (zero : Omitted t) (ok : Ranges (input r ps s a))
    (fixed : ∀ i, i < 48 → i ≠ 2 → i ≠ 3 → triple t.mem i = triple s.mem i)
    (opening : ∀ i, i < 144 → expected (tip j qs t) b i = expected (tip r ps s) a i) :
    Ranges (input j qs t b) := by
  apply ok.lower
  intro i hi
  rw [input,input,opening i hi]
  by_cases old : 69 ≤ i
  · exact default_le _ _ _ (zero.field old hi)
  by_cases mark : 48 ≤ i
  · apply present_le
    rw [expected,dif_pos (show 48 ≤ i ∧ i < 69 by omega)]
    rfl
  by_cases two : i = 2
  · apply present_le
    subst i
    rfl
  by_cases three : i = 3
  · apply present_le
    subst i
    rfl
  simp only [fixed i (by omega) two three,le_refl]

#print axioms default_le
#print axioms present_le
#print axioms Omitted.transfer
#print axioms Omitted.field
#print axioms Ranges.lower
#print axioms Omitted.ranges
end Alias29.U2752.Signer.Scan.OwnerFinish
