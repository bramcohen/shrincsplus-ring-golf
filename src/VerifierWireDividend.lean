import Wire2752HighStride

/-! The mixed-radix dividend at every fixed field and at the entry
to the path loop. The running product excludes the salt, whose
high radix is one. Indices count completed fixed descriptors. -/
namespace Alias29.U2752.Verifier.FixedWire
open ShrincsGolf
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 25000

def stride (i : Nat) := ((List.range i).map fun j => (fixed (j+1)).getD 0 0).prod
def dividend (b : Bytes 2752) (i : Nat) := b.toNat / 256^2549 / stride i

variable {k : Fin 4}

theorem stride_layout (k : Fin 4) (i : Nat) (hi : i ≤ 143) :
    stride i = Wire.highStart (Wire.layout k) (i+1) := by
  rcases hi.eq_or_lt with rfl | lt
  · have e := Wire.highStart_path k 0
    simp only [Fin.val_zero, Nat.add_zero, List.range_zero, List.map_nil, List.prod_nil,
      Nat.mul_one] at e
    exact e.symm
  · exact (Wire.highStart_fixed k ⟨i,lt⟩).symm

/-- Removing the digits of a prefix leaves precisely the high strip
of the tail, with no nonzero leading part required. -/
private theorem tail {L : List (Nat × Nat)} {v : List Nat} (h : Wire.Bounded L v) (i : Nat) :
    (Wire.Split.refPack L v).2 / Wire.highStart L i =
      (Wire.Split.refPack (L.drop i) (v.drop i)).2 := by
  induction h generalizing i with
  | nil => simp [Wire.Split.refPack]
  | @cons p x L xs bound _ ih =>
    cases i with
    | zero => simp [Wire.highStart]
    | succ i =>
      have pos : 0 < p.2 := Nat.pos_of_ne_zero fun e => by
        rw [e, Nat.mul_zero] at bound
        exact Nat.not_lt_zero _ bound
      have digit : x / 2^p.1 < p.2 :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [Nat.mul_comm]; exact bound)
      simp only [Wire.Split.refPack, Wire.highStart, List.take_succ_cons, List.map_cons,
        List.prod_cons, List.drop_succ_cons]
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt digit, Nat.zero_add]
      exact ih i

theorem packed_dividend (sig : Wire.Sig2752 k) (i : Nat) (hi : i ≤ 143) :
    dividend (Wire.pack sig) i =
      (Wire.Split.refPack ((Wire.layout k).drop (i+1)) ((Wire.fields sig).drop (i+1))).2 := by
  obtain ⟨packed, low, _⟩ := Wire.pack_toNat sig
  rw [dividend, packed, Nat.add_mul_div_left _ _ (by positivity : 0 < 256^2549),
    Nat.div_eq_of_lt low, Nat.zero_add, stride_layout k i hi]
  exact tail (Wire.bounded_fields k sig) _

/-- The 36 path fields in their original wire order, without fixed fields. -/
theorem to_paths (sig : Wire.Sig2752 k) :
    dividend (Wire.pack sig) 143 =
      (Wire.Split.refPack (List.ofFn fun j => (104, pathRadix (Wire.pathMod k j)))
        (List.ofFn fun j => (sig.path j).val)).2 := by
  rw [packed_dividend sig 143 le_rfl]
  rfl

def pathProduct (k : Fin 4) := ((moduli k.val).map pathRadix).prod

/-- The same boundary works for arbitrary bytes. A high strip outside
the codec range leaves at least a full path product after the fixed loop. -/
theorem invalid (k : Fin 4) (b : Bytes 2752) :
    Wire.unpack k b = none ↔ pathProduct k ≤ dividend b 143 := by
  have pos : 0 < stride 143 := by decide +kernel
  rw [Wire.unpack_eq_none_iff, dividend, Nat.le_div_iff_mul_le pos,
    Nat.le_div_iff_mul_le (by positivity : 0 < 256^2549),
    Nat.mul_comm (pathProduct k), Nat.mul_comm _ (256^2549)]
  rfl

theorem in_range (sig : Wire.Sig2752 k) :
    dividend (Wire.pack sig) 143 < pathProduct k := by
  rw [← not_le, ← invalid, Wire.unpack_pack]
  simp

end Alias29.U2752.Verifier.FixedWire
