import Uniform2754ChainSupportMask
import Uniform2754ChainCompactStore

/-! Check the actual 53-bit tag reader at every address on the 486
destination pages. After depth four the reader ignores the width.
Checking short intervals keeps the kernel's reduction cache small. -/
namespace Uniform2754.ChainCompact.Coverage
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 200000

def pageScan (q u b : ℕ) :=
  scan ((Page.Dataset.store q u).tags b) (Page.cap q) (family u b)

def stripeScan (u b start len : ℕ) :=
  (List.range len).all fun j => pageScan (j+start) u b

def Checked (u b : ℕ) :=
  stripeScan u b 2 9 = true ∧ stripeScan u b 11 6 = true ∧
  stripeScan u b 17 6 = true ∧ stripeScan u b 23 6 = true

theorem stripe_ok {u b start len : ℕ} (ok : stripeScan u b start len = true)
    (q : ℕ) (lo : start ≤ q) (hi : q < start+len) : pageScan q u b = true := by
  have e := List.all_eq_true.mp ok (q-start) (List.mem_range.mpr (by omega))
  rwa [show q-start+start=q by omega] at e

-- Finish each kernel check before queuing another large reader application.
section
set_option Elab.async false

theorem tags1_16_2 : stripeScan 16 1 2 9 = true := by decide +kernel
theorem tags1_16_11 : stripeScan 16 1 11 6 = true := by decide +kernel
theorem tags1_16_17 : stripeScan 16 1 17 6 = true := by decide +kernel
theorem tags1_16_23 : stripeScan 16 1 23 6 = true := by decide +kernel
theorem tags1_16 : Checked 16 1 :=
  ⟨tags1_16_2,tags1_16_11,tags1_16_17,tags1_16_23⟩

theorem tags1_32_2 : stripeScan 32 1 2 9 = true := by decide +kernel
theorem tags1_32_11 : stripeScan 32 1 11 6 = true := by decide +kernel
theorem tags1_32_17 : stripeScan 32 1 17 6 = true := by decide +kernel
theorem tags1_32_23 : stripeScan 32 1 23 6 = true := by decide +kernel
theorem tags1_32 : Checked 32 1 :=
  ⟨tags1_32_2,tags1_32_11,tags1_32_17,tags1_32_23⟩

theorem tags1_64_2 : stripeScan 64 1 2 9 = true := by decide +kernel
theorem tags1_64_11 : stripeScan 64 1 11 6 = true := by decide +kernel
theorem tags1_64_17 : stripeScan 64 1 17 6 = true := by decide +kernel
theorem tags1_64_23 : stripeScan 64 1 23 6 = true := by decide +kernel
theorem tags1_64 : Checked 64 1 :=
  ⟨tags1_64_2,tags1_64_11,tags1_64_17,tags1_64_23⟩

theorem tags2_16_2 : stripeScan 16 2 2 9 = true := by decide +kernel
theorem tags2_16_11 : stripeScan 16 2 11 6 = true := by decide +kernel
theorem tags2_16_17 : stripeScan 16 2 17 6 = true := by decide +kernel
theorem tags2_16_23 : stripeScan 16 2 23 6 = true := by decide +kernel
theorem tags2_16 : Checked 16 2 :=
  ⟨tags2_16_2,tags2_16_11,tags2_16_17,tags2_16_23⟩

theorem tags2_32_2 : stripeScan 32 2 2 9 = true := by decide +kernel
theorem tags2_32_11 : stripeScan 32 2 11 6 = true := by decide +kernel
theorem tags2_32_17 : stripeScan 32 2 17 6 = true := by decide +kernel
theorem tags2_32_23 : stripeScan 32 2 23 6 = true := by decide +kernel
theorem tags2_32 : Checked 32 2 :=
  ⟨tags2_32_2,tags2_32_11,tags2_32_17,tags2_32_23⟩

theorem tags2_64_2 : stripeScan 64 2 2 9 = true := by decide +kernel
theorem tags2_64_11 : stripeScan 64 2 11 6 = true := by decide +kernel
theorem tags2_64_17 : stripeScan 64 2 17 6 = true := by decide +kernel
theorem tags2_64_23 : stripeScan 64 2 23 6 = true := by decide +kernel
theorem tags2_64 : Checked 64 2 :=
  ⟨tags2_64_2,tags2_64_11,tags2_64_17,tags2_64_23⟩

theorem tags3_16_2 : stripeScan 16 3 2 9 = true := by decide +kernel
theorem tags3_16_11 : stripeScan 16 3 11 6 = true := by decide +kernel
theorem tags3_16_17 : stripeScan 16 3 17 6 = true := by decide +kernel
theorem tags3_16_23 : stripeScan 16 3 23 6 = true := by decide +kernel
theorem tags3_16 : Checked 16 3 :=
  ⟨tags3_16_2,tags3_16_11,tags3_16_17,tags3_16_23⟩

theorem tags3_32_2 : stripeScan 32 3 2 9 = true := by decide +kernel
theorem tags3_32_11 : stripeScan 32 3 11 6 = true := by decide +kernel
theorem tags3_32_17 : stripeScan 32 3 17 6 = true := by decide +kernel
theorem tags3_32_23 : stripeScan 32 3 23 6 = true := by decide +kernel
theorem tags3_32 : Checked 32 3 :=
  ⟨tags3_32_2,tags3_32_11,tags3_32_17,tags3_32_23⟩

theorem tags3_64_2 : stripeScan 64 3 2 9 = true := by decide +kernel
theorem tags3_64_11 : stripeScan 64 3 11 6 = true := by decide +kernel
theorem tags3_64_17 : stripeScan 64 3 17 6 = true := by decide +kernel
theorem tags3_64_23 : stripeScan 64 3 23 6 = true := by decide +kernel
theorem tags3_64 : Checked 64 3 :=
  ⟨tags3_64_2,tags3_64_11,tags3_64_17,tags3_64_23⟩

theorem tags4_16_2 : stripeScan 16 4 2 9 = true := by decide +kernel
theorem tags4_16_11 : stripeScan 16 4 11 6 = true := by decide +kernel
theorem tags4_16_17 : stripeScan 16 4 17 6 = true := by decide +kernel
theorem tags4_16_23 : stripeScan 16 4 23 6 = true := by decide +kernel
theorem tags4_16 : Checked 16 4 :=
  ⟨tags4_16_2,tags4_16_11,tags4_16_17,tags4_16_23⟩

theorem tags4_32_2 : stripeScan 32 4 2 9 = true := by decide +kernel
theorem tags4_32_11 : stripeScan 32 4 11 6 = true := by decide +kernel
theorem tags4_32_17 : stripeScan 32 4 17 6 = true := by decide +kernel
theorem tags4_32_23 : stripeScan 32 4 23 6 = true := by decide +kernel
theorem tags4_32 : Checked 32 4 :=
  ⟨tags4_32_2,tags4_32_11,tags4_32_17,tags4_32_23⟩

theorem tags4_64_2 : stripeScan 64 4 2 9 = true := by decide +kernel
theorem tags4_64_11 : stripeScan 64 4 11 6 = true := by decide +kernel
theorem tags4_64_17 : stripeScan 64 4 17 6 = true := by decide +kernel
theorem tags4_64_23 : stripeScan 64 4 23 6 = true := by decide +kernel
theorem tags4_64 : Checked 64 4 :=
  ⟨tags4_64_2,tags4_64_11,tags4_64_17,tags4_64_23⟩

theorem tags5_16_2 : stripeScan 16 5 2 9 = true := by decide +kernel
theorem tags5_16_11 : stripeScan 16 5 11 6 = true := by decide +kernel
theorem tags5_16_17 : stripeScan 16 5 17 6 = true := by decide +kernel
theorem tags5_16_23 : stripeScan 16 5 23 6 = true := by decide +kernel
theorem tags5_16 : Checked 16 5 :=
  ⟨tags5_16_2,tags5_16_11,tags5_16_17,tags5_16_23⟩

theorem tags6_16_2 : stripeScan 16 6 2 9 = true := by decide +kernel
theorem tags6_16_11 : stripeScan 16 6 11 6 = true := by decide +kernel
theorem tags6_16_17 : stripeScan 16 6 17 6 = true := by decide +kernel
theorem tags6_16_23 : stripeScan 16 6 23 6 = true := by decide +kernel
theorem tags6_16 : Checked 16 6 :=
  ⟨tags6_16_2,tags6_16_11,tags6_16_17,tags6_16_23⟩

theorem tags7_16_2 : stripeScan 16 7 2 9 = true := by decide +kernel
theorem tags7_16_11 : stripeScan 16 7 11 6 = true := by decide +kernel
theorem tags7_16_17 : stripeScan 16 7 17 6 = true := by decide +kernel
theorem tags7_16_23 : stripeScan 16 7 23 6 = true := by decide +kernel
theorem tags7_16 : Checked 16 7 :=
  ⟨tags7_16_2,tags7_16_11,tags7_16_17,tags7_16_23⟩

theorem tags8_16_2 : stripeScan 16 8 2 9 = true := by decide +kernel
theorem tags8_16_11 : stripeScan 16 8 11 6 = true := by decide +kernel
theorem tags8_16_17 : stripeScan 16 8 17 6 = true := by decide +kernel
theorem tags8_16_23 : stripeScan 16 8 23 6 = true := by decide +kernel
theorem tags8_16 : Checked 16 8 :=
  ⟨tags8_16_2,tags8_16_11,tags8_16_17,tags8_16_23⟩

theorem tags9_16_2 : stripeScan 16 9 2 9 = true := by decide +kernel
theorem tags9_16_11 : stripeScan 16 9 11 6 = true := by decide +kernel
theorem tags9_16_17 : stripeScan 16 9 17 6 = true := by decide +kernel
theorem tags9_16_23 : stripeScan 16 9 23 6 = true := by decide +kernel
theorem tags9_16 : Checked 16 9 :=
  ⟨tags9_16_2,tags9_16_11,tags9_16_17,tags9_16_23⟩

theorem tags10_16_2 : stripeScan 16 10 2 9 = true := by decide +kernel
theorem tags10_16_11 : stripeScan 16 10 11 6 = true := by decide +kernel
theorem tags10_16_17 : stripeScan 16 10 17 6 = true := by decide +kernel
theorem tags10_16_23 : stripeScan 16 10 23 6 = true := by decide +kernel
theorem tags10_16 : Checked 16 10 :=
  ⟨tags10_16_2,tags10_16_11,tags10_16_17,tags10_16_23⟩

end

theorem checked (u b : ℕ) (hu : u=16 ∨ u=32 ∨ u=64) (hb : 1 ≤ b) (hb' : b ≤ 10) :
    Checked u b := by
  interval_cases b
  · rcases hu with rfl|rfl|rfl
    · exact tags1_16
    · exact tags1_32
    · exact tags1_64
  · rcases hu with rfl|rfl|rfl
    · exact tags2_16
    · exact tags2_32
    · exact tags2_64
  · rcases hu with rfl|rfl|rfl
    · exact tags3_16
    · exact tags3_32
    · exact tags3_64
  · rcases hu with rfl|rfl|rfl
    · exact tags4_16
    · exact tags4_32
    · exact tags4_64
  · exact tags5_16
  · exact tags6_16
  · exact tags7_16
  · exact tags8_16
  · exact tags9_16
  · exact tags10_16

theorem page_ok (q u b : ℕ) (hq : 2 ≤ q) (hq' : q ≤ 28)
    (hu : u=16 ∨ u=32 ∨ u=64) (hb : 1 ≤ b) (hb' : b ≤ 10) :
    pageScan q u b = true := by
  obtain ⟨a,c,d,e⟩ := checked u b hu hb hb'
  by_cases z : q < 11
  · exact stripe_ok a q hq (by omega)
  by_cases w : q < 17
  · exact stripe_ok c q (by omega) (by omega)
  by_cases t : q < 23
  · exact stripe_ok d q (by omega) (by omega)
  exact stripe_ok e q (by omega) (by omega)

#print axioms page_ok
end Uniform2754.ChainCompact.Coverage
