import Alias29CheckMath
namespace Alias29.Digest
set_option maxHeartbeats 16000
theorem col_order (u : X × X × Output × Aux) :
    (order u).1.2.1 = u.2.2.1.1.1 := by
  rcases u with ⟨x,y,⟨⟨a,b⟩,z⟩,q⟩
  rfl
theorem col_expand (c : Cells) : (expand c).1.1.val = (point c.1.val).1 := rfl
theorem col_layout (x : Accepted) :
    (layout x).1.2.1.val =
      (point (flatIndex (carry x.val) (limbs x.val).2.1.val (x.val.val%2^64))).1 := by
  let u := permute (fields (accepted x))
  have a := congrArg (fun j : Physical => j.1.2.1.val) (layout_order x)
  have b := congrArg Fin.val (col_order (mapped u))
  have c := congrArg (fun j : Output => j.1.1.val) (mapped_output u)
  have d := congrArg (fun j : Output => j.1.1.val) (map_expand (joined u.2.2.1))
  have e := col_expand (flatten (joined u.2.2.1))
  have f := congrArg (fun j => (point j).1) (flatIndex_layout x)
  exact a.trans (b.trans (c.trans (d.trans (e.trans f))))
#print axioms col_layout
end Alias29.Digest
namespace Alias29.Images.Check
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot
set_option maxHeartbeats 140000
def Words (s : MachineState) (a : BitVec 256) :=
  s.getMem 4160 = a.extractLsb' 0 64 ∧ s.getMem 4168 = a.extractLsb' 64 64 ∧
  s.getMem 4176 = a.extractLsb' 128 64 ∧ s.getMem 4184 = a.extractLsb' 192 64

def gate (v w z raw : Word) : Answer :=
  let q := rv64_divu v 87300939375#64 * 33546#64 + rv64_divu z 274941996890625#64
  if !BitVec.ult v 1125832914180000#64 then none else
  if !BitVec.ult w 4611602113846453125#64 then none else
  if !BitVec.ult z 9223204227692906250#64 then none else
  if !BitVec.ult q 432608196#64 then none else output v raw q 108098

theorem gate_at {s : MachineState} {a : BitVec 256} (hr : At s 16775792 ro)
    (h : Words s a) : A0 s = gate (xv a) (xw a) (xz a) (xraw a) := by
  obtain ⟨r,v,w,z⟩ := h
  unfold A0 last3 last2 last carry
  dsimp only
  rw [r,v,w,z,takeBits _ _ _ (by decide),takeBits _ _ _ (by decide),takeBits _ _ _ (by decide)]
  have h0 : s.getMem 16776304 = constWord 0 := roWord hr 0 (by decide)
  have h1 : s.getMem (16776304+8) = constWord 1 := roWord hr 1 (by decide)
  have h2 : s.getMem (16776304+16) = constWord 2 := roWord hr 2 (by decide)
  have h3 : s.getMem (16776304+24) = constWord 3 := roWord hr 3 (by decide)
  have h4 : s.getMem (16776304+32) = constWord 4 := roWord hr 4 (by decide)
  have h5 : s.getMem (16776304+40) = constWord 5 := roWord hr 5 (by decide)
  have h6 : s.getMem (16776304+48) = constWord 6 := roWord hr 6 (by decide)
  have h7 : s.getMem (16776304+56) = constWord 7 := roWord hr 7 (by decide)
  rw [h0,h1,h2,h3,h4,h5,h6,h7]
  rfl
def val (v z raw : Word) := output v raw
  (rv64_divu v 87300939375#64 * 33546#64 + rv64_divu z 274941996890625#64) 108098

theorem gateEq (v w z raw : Word) :
    (gateN v.toNat w.toNat z.toNat → gate v w z raw = val v z raw) ∧
    (¬gateN v.toNat w.toNat z.toNat → gate v w z raw = none) := by
  unfold gate gateN val
  dsimp only
  have hn (a b : Word) : (!BitVec.ult a b) = true ↔ ¬a.toNat < b.toNat := by simp [BitVec.ult]
  simp only [hn,quotient,
    Nat.div_lt_iff_lt_mul (by decide : 0 < 87300939375),
    Nat.div_lt_iff_lt_mul (by decide : 0 < 274941996890625)]
  change let q := carryN v.toNat z.toNat
         let P := v.toNat < 1125832914180000 ∧ w.toNat < 4611602113846453125 ∧
           z.toNat < 9223204227692906250 ∧ q < 432608196
         let a := val v z raw
         let b := if ¬v.toNat < 1125832914180000 then none else
           if ¬w.toNat < 4611602113846453125 then none else
           if ¬z.toNat < 9223204227692906250 then none else
           if ¬q < 432608196 then none else a
         (P → b = a) ∧ (¬P → b = none)
  dsimp only
  split_ifs <;> simp_all
end Alias29.Images.Check
