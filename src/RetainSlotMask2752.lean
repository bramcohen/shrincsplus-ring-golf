import RetainFrontChecks2752

namespace RetainFrontFloor2752
open RetainFrontFields2752 WarmDemand2752
set_option autoImplicit false
set_option maxRecDepth 5000
set_option Elab.async false

def slotTest (q i : Nat) : Bool :=
  let m := min q 8 * 2^i
  let l := WarmCaps2752.invoice (word q) q (29+i) q - 2*m
  let w := support (earlyList q i) 0
  decide (0 < l) && ((w >>> index l) &&& mask (m+1)) == 0

def selectedTests (q : Nat) := [1,2,3].all (slotTest q)

theorem selected6 : selectedTests 6 = true := by decide +kernel
theorem selected7 : selectedTests 7 = true := by decide +kernel
theorem selected8 : selectedTests 8 = true := by decide +kernel
theorem selected9 : selectedTests 9 = true := by decide +kernel
theorem selected10 : selectedTests 10 = true := by decide +kernel
theorem selected11 : selectedTests 11 = true := by decide +kernel
theorem selected12 : selectedTests 12 = true := by decide +kernel
theorem selected13 : selectedTests 13 = true := by decide +kernel
theorem selected14 : selectedTests 14 = true := by decide +kernel
theorem selected15 : selectedTests 15 = true := by decide +kernel
theorem selected16 : selectedTests 16 = true := by decide +kernel
theorem selected17 : selectedTests 17 = true := by decide +kernel
theorem selected18 : selectedTests 18 = true := by decide +kernel
theorem selected19 : selectedTests 19 = true := by decide +kernel

theorem selected (q i : Nat) (lo : 6 ≤ q) (hi : q ≤ 19) (hp : 0 < i) (hu : i < 4) :
    slotTest q i = true := by
  suffices h : selectedTests q = true by
    apply List.all_eq_true.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  by_cases h : q = 6
  · subst q; exact selected6
  by_cases h : q = 7
  · subst q; exact selected7
  by_cases h : q = 8
  · subst q; exact selected8
  by_cases h : q = 9
  · subst q; exact selected9
  by_cases h : q = 10
  · subst q; exact selected10
  by_cases h : q = 11
  · subst q; exact selected11
  by_cases h : q = 12
  · subst q; exact selected12
  by_cases h : q = 13
  · subst q; exact selected13
  by_cases h : q = 14
  · subst q; exact selected14
  by_cases h : q = 15
  · subst q; exact selected15
  by_cases h : q = 16
  · subst q; exact selected16
  by_cases h : q = 17
  · subst q; exact selected17
  by_cases h : q = 18
  · subst q; exact selected18
  by_cases h : q = 19
  · subst q; exact selected19
  omega

theorem slot_dead {q i μ : Nat} (lo : 6 ≤ q) (hi : q ≤ 19)
    (hp : 0 < i) (hu : i < 4) (hm : μ ≤ min q 8) :
    ¬live (earlyList q i) 0 (root q (word q) i μ) := by
  have hc := selected q i lo hi hp hu
  simp only [slotTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  have hs := Nat.mul_le_mul_right (2^i) hm
  have e : root q (word q) i μ =
      WarmCaps2752.invoice (word q) q (29+i) q - 2*(min q 8 * 2^i) +
        2*(min q 8 * 2^i - μ * 2^i) := by
    have hl := hc.1
    rw [root, Nat.pow_succ, ← Nat.mul_assoc]
    omega
  rw [e]
  exact clear hc.1 (Nat.sub_le _ _) hc.2

end RetainFrontFloor2752
