import Uniform2752InteriorBandTraceMark

/-! It suffices to budget the full path product on each trace.
If a trace is unmarked then its selected fiber must be empty. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Finset InteriorFoldRecur
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X I : Type} {n : ℕ}

def Program.product (g : Program X) (u : Program.Trace X n) :=
  g.init u.1 * (pathW g.w 0 u.1 u.2 * g.guard (vert u.1 u.2 (Fin.last n)))

theorem Program.trace_pay (g : Program X) (S : Finset I) (keys : I → PathKey) (plan : Plan)
    (k : Fin 3) (q : ℕ) (c : Case) (hn : 9 ≤ n)
    (trace : I → Program.Trace X n) (fee : I → ℚ) (exits : I → Fin 9 → ℕ)
    (matchesBand : ∀ i ∈ S, (keys i).Matches plan k q c)
    (key : ∀ i ∈ S, (keys i).exits = adjusted k (exits i))
    (marks : ∀ i ∈ S, g.exitMarks (trace i) hn plan k q c (exits i))
    (full : ∀ u, ∑ i ∈ S with trace i = u, fee i ≤ g.product u)
    (u : Program.Trace X n) :
    ∑ i ∈ S with trace i = u, fee i ≤ g.charge u := by
  by_cases h : marked g.mark 0 u.1 u.2
  · simpa only [charge,h,if_true,mul_one,product] using full u
  have empty : S.filter (fun i => trace i = u) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨mem,e⟩ := mem_filter.mp hi
    apply h
    rw [← e]
    exact (marks i mem).markedPath (matchesBand i mem) (key i mem)
  simp [empty,charge,h]

#print axioms Program.trace_pay
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
