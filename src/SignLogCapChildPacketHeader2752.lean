import SignLogCapChildRealPackets2752

/-! See docs/reduction/SignLogCapChildPhysicalTree2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (mkQuery query_word unpackWord)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
  (joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.Shortage (Ans)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable {h : Height} {g : Hash} {t : MachineState} {i j k : Nat}

theorem innerBounds (lo : 2 ≤ j) (hi : j < h.count) :
    2^j.log2 ≤ j ∧ j < 64 ∧ j.log2 < h.value.toNat ∧ h.value.toNat ≤ 6 := by
  have pow : 2^j.log2 ≤ j := Nat.log2_self_le (by omega)
  have width := (Heap.width h).2
  have eq : h.count = 2^h.value.toNat := by cases h <;> rfl
  refine ⟨pow,by omega,?_,by cases h <;> decide⟩
  by_contra bad
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt bad)
  omega

theorem readHeader (x : RowLabel × RowLabel) :
    unpackWord (joinQuery h t j x).2 0 = joinHeader h.value.toNat j.log2 j := by
  unfold joinQuery
  rw [query_word 1 (by decide) _ (by decide)]
  rfl

theorem headerFields (lo : 2 ≤ j) (hi : j < h.count) :
    let w := (joinHeader h.value.toNat j.log2 j).toNat
    w % 2^16 = 1536 ∧ w / 2^28 = h.value.toNat-1-j.log2 ∧
      w / 2^16 % 2^12 = j-2^j.log2 := by
  obtain ⟨pow,small,d,top⟩ := innerBounds lo hi
  simp only [joinHeader,BitVec.toNat_ofNat]
  have off : j - 2^j.log2 < 64 := lt_of_le_of_lt (Nat.sub_le _ _) small
  have sm : 6*2^8 + (h.value.toNat-1-j.log2)*2^28 + (j-2^j.log2)*2^16 < 2^64 := by omega
  rw [Nat.mod_eq_of_lt sm]
  omega

theorem joinIndex (li : 2 ≤ i) (hi : i < h.count) (lj : 2 ≤ j) (hj : j < h.count)
    {x y : RowLabel × RowLabel} (eq : joinQuery h t i x = joinQuery h t j y) :
    i = j := by
  have e := readHeader (h := h) (t := t) (j := i) x
  rw [eq,readHeader] at e
  obtain ⟨_,di,oi⟩ := headerFields li hi
  obtain ⟨_,dj,oj⟩ := headerFields lj hj
  rw [e] at dj oj
  have bi := innerBounds li hi
  have bj := innerBounds lj hj
  have d : i.log2 = j.log2 := by omega
  have off := oi.symm.trans oj
  have e := Nat.sub_add_cancel bi.1
  rw [off,d,Nat.sub_add_cancel bj.1] at e
  exact e.symm

end
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
