import Return
namespace Return2049
open Finset

-- A contact fixes the endpoint to a length-16 interval modulo 2049.
theorem radius (m : ℕ) (h : active m) :
    ∃ k : ℕ, 2049*k ≤ m+4 ∧ m ≤ 2049*k+11 := by
  unfold active touch at h
  rcases h with (h|h)|(h|h)|(h|h)
  · exact ⟨4*((2*(m/(2*4)))/2049),by omega,by omega⟩
  · exact ⟨4*((2*(m/(2*4))+1)/2049),by omega,by omega⟩
  · exact ⟨2*((2*(m/(2*2)))/2049),by omega,by omega⟩
  · exact ⟨2*((2*(m/(2*2))+1)/2049),by omega,by omega⟩
  · exact ⟨(2*(m/(2*1)))/2049,by omega,by omega⟩
  · exact ⟨(2*(m/(2*1))+1)/2049,by omega,by omega⟩

theorem offset (m t : ℕ) (h : active m) (ht : t < 8) :
    ∃ d : ℤ, -11 ≤ d ∧ d ≤ 11 ∧ (m:ℤ)%2049 = (t+d)%2049 := by
  obtain ⟨k,hk,g⟩ := radius m h
  refine ⟨(m:ℤ) - 2049*k - t,by omega,by omega,?_⟩
  rw [show (t:ℤ) + (m - 2049*(k:ℤ) - t) = m - 2049*(k:ℤ) by ring,
    Int.sub_mul_emod_self_left]

theorem few (l : ℕ) (s : Finset ℕ)
    (h : ∀ m ∈ s, l ≤ m ∧ m < l+512 ∧ active m) : s.card ≤ 16 := by
  have e (m : ℕ) (hm : m ∈ s) : (m+4)%2049 < 16 := by
    obtain ⟨k,hk,g⟩ := radius m (h m hm).2.2
    rw [show m+4=m+4-2049*k+2049*k by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    omega
  have le : s.card ≤ (range 16).card := by
    apply card_le_card_of_injOn (fun m => (m+4)%2049)
    · exact fun x hx => mem_range.mpr (e x hx)
    · intro x hx y hy eq
      have hx' := h x hx
      have hy' := h y hy
      change (x+4)%2049 = (y+4)%2049 at eq
      omega
  simpa using le

-- Successive contacts on a single route form runs. Subtracting the
-- expected number of noninitial runs gives a lower bound on ever touching.
theorem idleBudget (idle starts repeats : ℚ)
    (he : idle ≤ 1-starts+repeats)
    (hs : starts = 111/2049)
    (hr : repeats ≤ (10/2049)*(8*(16/512)+7*(80/4096)+21*(10/2048))) :
    idle * (2049/2048) ≤ 1944/2048 := by
  linarith

theorem thirdPrice (l : ℕ) (h : window l) (f : ℕ → ℚ) (hn : ∀ i, 0 ≤ f i)
    (hm : ∀ x y, ¬touch x 4 → late x = late y → f x ≤ f y) :
    (∑ v : Fin 512, f (l+v.val))/512 ≤
    16 * (∑ m ∈ Ico 8 16392, f m)/(8*1944) := by
  have hz : 0 ≤ ∑ m ∈ Ico 8 16392, f m := sum_nonneg fun m _ => hn m
  linarith [duplicate l h f hn hm]

#print axioms radius
#print axioms offset
#print axioms few
#print axioms idleBudget
#print axioms thirdPrice
end Return2049
