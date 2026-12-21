import Uniform2754IncompleteD1Products

namespace Uniform2754.D1.Fresh

/-- A continuation, after multiplying by the population factor at its
source, has an increasing convex coefficient at the terminal count.
Only loads through 28 use the ungrouped reset. Shape and nonnegativity
hold on all naturals, while the continuation identity is local to that range. -/
def Factors (u : ℚ) (c n : ℕ) (f : ℕ → ℚ) :=
  ∃ g : ℕ → ℚ, Shape c g ∧ (∀ q, 0 ≤ g q) ∧
    ∀ q ≤ 28, basis u q n * f q = basis u q c * g q

variable {u : ℚ} {c n k a : ℕ} {f g : ℕ → ℚ}

theorem Factors.zero : Factors u c n (fun _ => 0) :=
  ⟨fun _ => 0,Shape.const _ _,fun _ => le_rfl,by simp⟩

theorem Factors.one : Factors u c c (fun _ => 1) :=
  ⟨fun _ => 1,Shape.const _ _,fun _ => zero_le_one,fun _ _ => rfl⟩

theorem Factors.congr (h : Factors u c n f)
    (eq : ∀ q, n ≤ q → f q = g q) : Factors u c n g := by
  obtain ⟨v,shape,nn,hv⟩ := h
  refine ⟨v,shape,nn,fun q hq => ?_⟩
  rw [←hv q hq]
  by_cases le : n ≤ q
  · rw [eq q le]
  unfold basis
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : q < n)]
  simp

theorem Factors.agree (h : Factors u c n f)
    (eq : ∀ q ≤ 28, f q = g q) : Factors u c n g := by
  obtain ⟨v,shape,nn,hv⟩ := h
  exact ⟨v,shape,nn,fun q hq => by rw [←eq q hq,hv q hq]⟩

theorem Factors.add (h : Factors u c n f) (e : Factors u c n g) :
    Factors u c n (fun q => f q + g q) := by
  obtain ⟨v,sh,nn,hv⟩ := h
  obtain ⟨w,sw,nw,hw⟩ := e
  refine ⟨fun q => v q + w q,sh.add sw,fun q => add_nonneg (nn q) (nw q),fun q hq => ?_⟩
  rw [mul_add,mul_add,hv q hq,hw q hq]

theorem Factors.scale (h : Factors u c n f) {b : ℚ} (pos : 0 ≤ b) :
    Factors u c n (fun q => b * f q) := by
  obtain ⟨v,sh,nn,hv⟩ := h
  refine ⟨fun q => b * v q,sh.scale pos,fun q => mul_nonneg pos (nn q),fun q hq => ?_⟩
  rw [mul_left_comm,hv q hq,mul_left_comm]

theorem Factors.advance (h : Factors u c (n+a) f) :
    Factors u c n (fun q => draw n a q * f q) := by
  obtain ⟨v,sh,nn,hv⟩ := h
  refine ⟨v,sh,nn,fun q hq => ?_⟩
  rw [←mul_assoc,draw,extend,hv q hq]

theorem Factors.release (h : Factors u c k f) (hk : k ≤ n) : Factors u c n f := by
  obtain ⟨v,sh,nn,hv⟩ := h
  have pos (q : ℕ) : 0 ≤ draw k (n-k) q := by unfold draw; positivity
  refine ⟨fun q => draw k (n-k) q * v q,(drawAll _ _ _).product sh pos nn,
    fun q => mul_nonneg (pos q) (nn q),fun q hq => ?_⟩
  rw [reset u q n k hk,mul_right_comm,hv q hq,mul_assoc,mul_comm (v q)]
  rfl

theorem Factors.list {I : Type} (l : List I) (v : I → ℕ → ℚ)
    (h : ∀ i ∈ l, Factors u c n (v i)) :
    Factors u c n (fun q => (l.map fun i => v i q).sum) := by
  induction l with
  | nil => simpa using (Factors.zero (u:=u) (n:=n) (c:=c))
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h x (by simp)).add (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

#print axioms Factors.release
#print axioms Factors.advance
#print axioms Factors.list
end Uniform2754.D1.Fresh
