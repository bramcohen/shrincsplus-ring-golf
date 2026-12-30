import SignLogHT3WalkAll2752
import SignLogHT3WalkStart2752

/-!
The walk's static charges in closed form (docs/reduction/SignLogHT3WalkReturnPlan2752.md,
"Frame-5 handoff and the closing budget"). Each sum over `6..411` is split where `cap j` and
`cap (2j)` are constant: `6, 8, 16, 32, 64, 103, 128, 206, 256, 412`.

* `walkStatic_eq` : `walkStatic = 277,094,241`.
* `joinBlocks_eq` : `joinBlocks = 40,160`.
* `walkSlack_eq` : `walkSlack = 277,123,004`.
* `walk_from` : from the walk entry, a `FixedSegment` to `WalkEnd` within 99,730 blocks and
  975,912,094 ordinary cycles (`β ≤ 59,570`, `mu ≤ 698,789,090`).
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

theorem sum_piece (g : Nat → Nat) {a b : Nat} (v : Nat) (hc : ∀ j, a ≤ j → j < b → g j = v) :
    ∑ j ∈ Finset.Ico a b, g j = (b - a) * v := by
  rw [Finset.sum_congr rfl (fun j hj => hc j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2),
    Finset.sum_const, Nat.card_Ico, smul_eq_mul]

theorem split_join_range (g : Nat → Nat) :
    ∑ j ∈ Finset.Ico 6 412, g j =
      (∑ j ∈ Finset.Ico 6 8, g j) + (∑ j ∈ Finset.Ico 8 16, g j) + (∑ j ∈ Finset.Ico 16 32, g j) +
      (∑ j ∈ Finset.Ico 32 64, g j) + (∑ j ∈ Finset.Ico 64 103, g j) +
      (∑ j ∈ Finset.Ico 103 128, g j) + (∑ j ∈ Finset.Ico 128 206, g j) +
      (∑ j ∈ Finset.Ico 206 256, g j) + ∑ j ∈ Finset.Ico 256 412, g j := by
  rw [← Finset.sum_Ico_consecutive g (show 6 ≤ 8 by omega) (show 8 ≤ 412 by omega),
    ← Finset.sum_Ico_consecutive g (show 8 ≤ 16 by omega) (show 16 ≤ 412 by omega),
    ← Finset.sum_Ico_consecutive g (show 16 ≤ 32 by omega) (show 32 ≤ 412 by omega),
    ← Finset.sum_Ico_consecutive g (show 32 ≤ 64 by omega) (show 64 ≤ 412 by omega),
    ← Finset.sum_Ico_consecutive g (show 64 ≤ 103 by omega) (show 103 ≤ 412 by omega),
    ← Finset.sum_Ico_consecutive g (show 103 ≤ 128 by omega) (show 128 ≤ 412 by omega),
    ← Finset.sum_Ico_consecutive g (show 128 ≤ 206 by omega) (show 206 ≤ 412 by omega),
    ← Finset.sum_Ico_consecutive g (show 206 ≤ 256 by omega) (show 256 ≤ 412 by omega)]
  ring

/-- The charge of one join frame, given its cap `C` and its children's cap `D`. -/
private theorem price_piece {a b C D : Nat} (hC : ∀ j, a ≤ j → j < b → cap j = C)
    (hD : ∀ j, a ≤ j → j < b → cap (2 * j) = D) :
    ∑ j ∈ Finset.Ico a b, (25 + combinePrice j) =
      (b - a) * (25 + (21 + 8 * ((D + 1) * D) + (7 * C + 16) * C + (14 * C + 47) * C + 17 * C)) :=
  sum_piece _ _ fun j h1 h2 => by unfold combinePrice; rw [hC j h1 h2, hD j h1 h2]

theorem price_part0 : ∑ j ∈ Finset.Ico 6 8, (25 + combinePrice j) = (8 - 6) * 49229886 :=
  sum_piece (a := 6) (b := 8) (fun j => 25 + combinePrice j) 49229886 fun j h1 h2 => by
    have e1 : cap j = 1492 := by unfold cap; split_ifs <;> omega
    have e2 : cap (2 * j) = 543 := by unfold cap; split_ifs <;> omega
    unfold combinePrice; rw [e1, e2]

theorem cap_part0 : ∑ j ∈ Finset.Ico 6 8, cap j = (8 - 6) * 1492 :=
  sum_piece (a := 6) (b := 8) (fun j => cap j) 1492 fun j h1 h2 => by
    unfold cap; split_ifs <;> omega

theorem price_part1 : ∑ j ∈ Finset.Ico 8 16, (25 + combinePrice j) = (16 - 8) * 6790771 :=
  sum_piece (a := 8) (b := 16) (fun j => 25 + combinePrice j) 6790771 fun j h1 h2 => by
    have e1 : cap j = 543 := by unfold cap; split_ifs <;> omega
    have e2 : cap (2 * j) = 263 := by unfold cap; split_ifs <;> omega
    unfold combinePrice; rw [e1, e2]

theorem cap_part1 : ∑ j ∈ Finset.Ico 8 16, cap j = (16 - 8) * 543 :=
  sum_piece (a := 8) (b := 16) (fun j => cap j) 543 fun j h1 h2 => by
    unfold cap; split_ifs <;> omega

theorem price_part2 : ∑ j ∈ Finset.Ico 16 32, (25 + combinePrice j) = (32 - 16) * 1734275 :=
  sum_piece (a := 16) (b := 32) (fun j => 25 + combinePrice j) 1734275 fun j h1 h2 => by
    have e1 : cap j = 263 := by unfold cap; split_ifs <;> omega
    have e2 : cap (2 * j) = 180 := by unfold cap; split_ifs <;> omega
    unfold combinePrice; rw [e1, e2]

theorem cap_part2 : ∑ j ∈ Finset.Ico 16 32, cap j = (32 - 16) * 263 :=
  sum_piece (a := 16) (b := 32) (fun j => cap j) 263 fun j h1 h2 => by
    unfold cap; split_ifs <;> omega

theorem price_part3 : ∑ j ∈ Finset.Ico 32 64, (25 + combinePrice j) = (64 - 32) * 861886 :=
  sum_piece (a := 32) (b := 64) (fun j => 25 + combinePrice j) 861886 fun j h1 h2 => by
    have e1 : cap j = 180 := by unfold cap; split_ifs <;> omega
    have e2 : cap (2 * j) = 144 := by unfold cap; split_ifs <;> omega
    unfold combinePrice; rw [e1, e2]

theorem cap_part3 : ∑ j ∈ Finset.Ico 32 64, cap j = (64 - 32) * 180 :=
  sum_piece (a := 32) (b := 64) (fun j => cap j) 180 fun j h1 h2 => by
    unfold cap; split_ifs <;> omega

theorem price_part4 : ∑ j ∈ Finset.Ico 64 103, (25 + combinePrice j) = (103 - 64) * 604942 :=
  sum_piece (a := 64) (b := 103) (fun j => 25 + combinePrice j) 604942 fun j h1 h2 => by
    have e1 : cap j = 144 := by unfold cap; split_ifs <;> omega
    have e2 : cap (2 * j) = 140 := by
      rw [cap, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    unfold combinePrice; rw [e1, e2]

theorem cap_part4 : ∑ j ∈ Finset.Ico 64 103, cap j = (103 - 64) * 144 :=
  sum_piece (a := 64) (b := 103) (fun j => cap j) 144 fun j h1 h2 => by
    unfold cap; split_ifs <;> omega

theorem price_part5 : ∑ j ∈ Finset.Ico 103 128, (25 + combinePrice j) = (128 - 103) * 448702 :=
  sum_piece (a := 103) (b := 128) (fun j => 25 + combinePrice j) 448702 fun j h1 h2 => by
    have e1 : cap j = 144 := by unfold cap; split_ifs <;> omega
    have e2 : cap (2 * j) = 14 := by unfold cap; split_ifs <;> omega
    unfold combinePrice; rw [e1, e2]

theorem cap_part5 : ∑ j ∈ Finset.Ico 103 128, cap j = (128 - 103) * 144 :=
  sum_piece (a := 103) (b := 128) (fun j => cap j) 144 fun j h1 h2 => by
    unfold cap; split_ifs <;> omega

theorem price_part6 : ∑ j ∈ Finset.Ico 128 206, (25 + combinePrice j) = (206 - 128) * 424302 :=
  sum_piece (a := 128) (b := 206) (fun j => 25 + combinePrice j) 424302 fun j h1 h2 => by
    have e1 : cap j = 140 := by unfold cap; split_ifs <;> omega
    have e2 : cap (2 * j) = 13 := by unfold cap; split_ifs <;> omega
    unfold combinePrice; rw [e1, e2]

theorem cap_part6 : ∑ j ∈ Finset.Ico 128 206, cap j = (206 - 128) * 140 :=
  sum_piece (a := 128) (b := 206) (fun j => cap j) 140 fun j h1 h2 => by
    unfold cap; split_ifs <;> omega

theorem price_part7 : ∑ j ∈ Finset.Ico 206 256, (25 + combinePrice j) = (256 - 206) * 5522 :=
  sum_piece (a := 206) (b := 256) (fun j => 25 + combinePrice j) 5522 fun j h1 h2 => by
    have e1 : cap j = 14 := by unfold cap; split_ifs <;> omega
    have e2 : cap (2 * j) = 5 := by unfold cap; split_ifs <;> omega
    unfold combinePrice; rw [e1, e2]

theorem cap_part7 : ∑ j ∈ Finset.Ico 206 256, cap j = (256 - 206) * 14 :=
  sum_piece (a := 206) (b := 256) (fun j => cap j) 14 fun j h1 h2 => by
    unfold cap; split_ifs <;> omega

theorem price_part8 : ∑ j ∈ Finset.Ico 256 412, (25 + combinePrice j) = (412 - 256) * 4875 :=
  sum_piece (a := 256) (b := 412) (fun j => 25 + combinePrice j) 4875 fun j h1 h2 => by
    have e1 : cap j = 13 := by unfold cap; split_ifs <;> omega
    have e2 : cap (2 * j) = 5 := by unfold cap; split_ifs <;> omega
    unfold combinePrice; rw [e1, e2]

theorem cap_part8 : ∑ j ∈ Finset.Ico 256 412, cap j = (412 - 256) * 13 :=
  sum_piece (a := 256) (b := 412) (fun j => cap j) 13 fun j h1 h2 => by
    unfold cap; split_ifs <;> omega

theorem walkStatic_eq : walkStatic = 277094241 := by
  unfold walkStatic
  rw [split_join_range (fun j => 25 + combinePrice j)]
  beta_reduce
  have p9 : ∑ _j ∈ Finset.Ico 412 824, 90 = 412 * 90 := by
    rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  rw [price_part0, price_part1, price_part2, price_part3, price_part4, price_part5, price_part6,
    price_part7, price_part8, p9]

theorem joinBlocks_eq : joinBlocks = 40160 := by
  unfold joinBlocks
  rw [split_join_range (fun j => cap j)]
  beta_reduce
  rw [cap_part0, cap_part1, cap_part2, cap_part3, cap_part4, cap_part5, cap_part6, cap_part7,
    cap_part8]

theorem walkSlack_eq : walkSlack = 277123004 := by
  unfold walkSlack; rw [walkStatic_eq]

variable {im : Image} {b rb ra : Word} {r : MachineState} {M : Nat → Nat} {c₀ st₀ : Nat → Nat}

/-- The walk from its entry `r` (first parent seek, frame 256, mode zero) in fixed numbers. -/
theorem walk_from (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (ret : TopCall.Code im rb) (hoff : TopSeek.loc b 65 + 648 = rb + 0x5c0)
    (hres : rb + 0x4b4 = TopSeek.loc b 159 + 4) (hash : Hash)
    (shape : Shape r M) (hc : ∀ j, c₀ j = if j = 512 then 1 else 0)
    (hst : ∀ j, st₀ j = if j = 256 then 1 else 0) (heap : Heap r r c₀ st₀ (fun _ => 0))
    (pc : r.pc = b) (x4 : r.getReg .x4 = frame 256) (x6 : r.getReg .x6 = frame 1)
    (x7 : r.getReg .x7 = 0) (ports : TopHash.Ports r)
    (x28 : r.getReg .x28 = frame 823) (ctrl : r.getReg .x3 = 0xb2000)
    (link : r.getMem 0xb2000 = ra) (free : ¬ Written r 0xb2000) (outs : Outs r)
    (above : ∀ j, 2 ≤ j → j < 824 → 0xc0000 ≤ listStart r j) :
    FixedSegment im hash (WalkEnd b r M ra) r 99730 975912094 := by
  have inv := Inv.start shape hc hst heap pc x4 x6 x7 ports
  have hb := beta_le c₀
  have hm := mu_le inv
  have w := walk_all seek tips twins batch comb hloc ret hoff hres hash x28 ctrl link free x6 ports
    outs above inv
  rw [joinBlocks_eq, walkSlack_eq] at w
  exact w.weaken (by omega) (by omega)

#print axioms walk_from
#print axioms walkStatic_eq
#print axioms joinBlocks_eq

end Alias29.U2752.SignerLog.HT3Walk
