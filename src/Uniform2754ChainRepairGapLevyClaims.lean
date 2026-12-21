import Uniform2754ChainRepairGapLevyTable

namespace Uniform2754.Levy

abbrev Claim := ℕ × ℕ × ℕ

def accepts (R h : ℕ) (xs : List Claim) :=
  let row := table R h (R*2^h) h
  check R h && xs.all fun x =>
    decide (x.1 ≤ 73) && decide (x.1 ≤ count R h) && decide (x.2.1 ≤ R*2^h) &&
      (bill R h x.2.1 x.1 row == x.2.2)

theorem accepted {R h : ℕ} {xs : List Claim} (a : accepts R h xs = true)
    {n d p : ℕ} (mem : (n,d,p) ∈ xs) :
    check R h = true ∧ n ≤ 73 ∧ n ≤ count R h ∧ d ≤ R*2^h ∧
      bill R h d n (table R h (R*2^h) h) = p := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at a
  obtain ⟨⟨⟨hn,le⟩,hd⟩,hp⟩ := a.2 _ mem
  exact ⟨a.1,hn,le,hd,hp⟩

#print axioms accepted
end Uniform2754.Levy
