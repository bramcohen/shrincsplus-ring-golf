import TreeCost2752
import Uniform2752RawPrice
import Uniform2752ShortCost

/-! Composing prices on the same shapes and lazy call recursion as
`TreeCost.calls`. Each join takes an independent raw tape and the product
of the child samples. Reusing a child shape twice still samples it twice. -/

namespace Uniform2752.TreeCost
open Trees Finset BigOperators ShrincsGolfCandidate.Match
open ShortCost (rate rate_bounds)
set_option autoImplicit false

/-- On one fixed tape a smaller demand can never request more work,
even if one or both children return too few matches. -/
theorem calls_mono (p : Shape) (x : Tape p) : Monotone (fun t => calls p t x) := by
  induction p with
  | leaf => exact monotone_const
  | join m n cap a b left right =>
    intro t u h
    have reads : Pair.used (n+n) t x.1 ≤ Pair.used (n+n) u x.1 := by
      refine card_le_card fun s hs => ?_
      exact mem_filter.mpr ⟨(mem_filter.mp hs).1, ((mem_filter.mp hs).2).trans_le h⟩
    simp only [calls]
    exact Nat.add_le_add (Nat.add_le_add reads
      (left x.2.1 (Nat.div_le_div_right (Nat.add_le_add_right reads 1))))
      (right x.2.2 (Nat.div_le_div_right reads))

/-- A finite sample that supplies all lists for a subtree. -/
structure Sample (p : Shape) where
  Ω : Type
  finite : Fintype Ω
  tape : Ω → Tape p

namespace Sample

variable {p q : Shape} {N m t : ℕ}

/-- One parent tape, left coordinates first, plus separate child draws. -/
def pair (x : Sample p) (y : Sample q) (N m t : ℕ) (hd : 1 < m) :
    Sample (level p m t q) :=
  let _ := x.finite
  let _ := y.finite
  { Ω := JoinPrice.Raw.Tape N (p.out + p.out) × x.Ω × y.Ω
    finite := inferInstance
    tape := fun a => (JoinPrice.Raw.labels hd a.1, x.tape a.2.1, y.tape a.2.2) }

noncomputable def moment (x : Sample p) (t : ℕ) : ℝ :=
  let _ := x.finite
  𝔼 a : x.Ω, rate ^ calls p t (x.tape a)

/-- An upper price for each prefix up to the output width. -/
def Upper (x : Sample p) (A : ℕ → ℕ) : Prop :=
  ∀ t ≤ p.out, x.moment t ≤ rate ^ A t

def fixed (a : Tape p) : Sample p :=
  ⟨Unit, inferInstance, fun _ => a⟩

theorem fixed_upper (a : Tape p) {k : ℕ} (h : bound p p.out ≤ k) :
    (fixed a).Upper (fun _ => k) := by
  intro u hu
  have e : (fixed a).moment u = rate ^ calls p u a := by
    change 𝔼 _ : Unit, rate ^ calls p u a = _
    rw [Fintype.expect_const]
  exact e.trans_le (pow_le_pow_right₀ rate_bounds.1 ((calls_le p hu a).trans h))

variable {x : Sample p} {y : Sample q} {A B : ℕ → ℕ}

/-- The demand can depend on these same tapes. Charge the full prefix
on each outcome before averaging. -/
theorem Upper.adaptive (h : x.Upper A) (demand : x.Ω → ℕ)
    (ht : ∀ ω, demand ω ≤ p.out) :
    let _ := x.finite
    𝔼 ω, rate ^ calls p (demand ω) (x.tape ω) ≤ rate ^ A p.out := by
  let _ := x.finite
  exact (ex_le_ex fun ω => pow_le_pow_right₀ rate_bounds.1
    (calls_mono p (x.tape ω) (ht ω))).trans (h p.out le_rfl)

private theorem left_fits (h : x.Upper A) :
    let _ := x.finite
    JoinPrice.Fits rate (fun u a => calls p u (x.tape a)) ((p.out + p.out + 1)/2) A := by
  intro _ u hu
  exact h u (by omega)

private theorem right_fits (h : y.Upper B) (eq : p.out = q.out) :
    let _ := y.finite
    JoinPrice.Fits rate (fun u a => calls q u (y.tape a)) ((p.out + p.out)/2) B := by
  intro _ u hu
  exact h u (by omega)

/-- Charge each child for the prefix demanded by this parent's own
raw labels. All three samples may have different types. -/
theorem Upper.pair (l : x.Upper A) (r : y.Upper B) (hN : 2^119 ≤ N)
    (i : Fin 3) (j : Fin 8) (t : ℕ) (hd : 1 < (JoinTails.moduli i).get j)
    (eq : p.out = q.out) (hn : p.out + p.out ≤ 2^15)
    (ha : Monotone A) (hb : Monotone B)
    (hc : JoinPrice.bill A B (p.out + p.out) - JoinPrice.bill A B 0 < 300000) :
    (x.pair y N ((JoinTails.moduli i).get j) t hd).Upper
      (JoinPrice.Raw.price ((JoinTails.moduli i).get j) (p.out + p.out) (JoinPrice.bill A B)) := by
  let _ := x.finite
  let _ := y.finite
  intro u _
  exact JoinPrice.Raw.compose hN hn hd rate_bounds.1 rate_bounds.2 ha hb
    (left_fits l) (right_fits r eq) hc u

/-- A deterministic charge for the parent reads can be cheaper than
rounding an exponential bound. The child bills remain moment bounds. -/
theorem Upper.capped {a b : ℕ} (l : x.Upper (fun _ => a)) (r : y.Upper (fun _ => b))
    (hN : 2^119 ≤ N) (t : ℕ) (hd : 1 < m) (eq : p.out = q.out) :
    (x.pair y N m t hd).Upper (fun _ => p.out + p.out + a + b) := by
  let _ := x.finite
  let _ := y.finite
  have : Nonempty (Fin N) := ⟨⟨0, lt_of_lt_of_le (by positivity) hN⟩⟩
  intro u _
  refine (JoinPrice.separate_map (N := p.out + p.out)
    (JoinPrice.Raw.labels (K := N) hd) rate_bounds.1 (left_fits l) (right_fits r eq) u).trans ?_
  rw [← Fintype.expect_const (ι := JoinPrice.Raw.Tape N (p.out + p.out))
    (rate ^ (p.out + p.out + a + b))]
  refine ex_le_ex fun _ => pow_le_pow_right₀ rate_bounds.1 ?_
  unfold JoinPrice.bill
  exact Nat.add_le_add_right (Nat.add_le_add_right
    ((card_filter_le _ _).trans_eq (card_range _)) _) _

/-- Compress a monotone price table using checks at just two demands. -/
def tiers (cut low high : ℕ) (u : ℕ) := if u ≤ cut then low else high

theorem tiers_mono {k a b : ℕ} (h : a ≤ b) : Monotone (tiers k a b) := by
  intro s t st
  unfold tiers
  split_ifs <;> omega

theorem Upper.tiers (h : x.Upper A) (ha : Monotone A) {k a b : ℕ}
    (low : A k ≤ a) (high : A p.out ≤ b) : x.Upper (Sample.tiers k a b) := by
  intro s hs
  refine (h s hs).trans (pow_le_pow_right₀ rate_bounds.1 ?_)
  unfold Sample.tiers
  split
  · exact (ha ‹_›).trans low
  · exact (ha hs).trans high

theorem Upper.cap (h : x.Upper A) (ha : Monotone A) {k : ℕ}
    (high : A p.out ≤ k) : x.Upper (fun _ => k) :=
  fun _ hs => (h _ hs).trans (pow_le_pow_right₀ rate_bounds.1 ((ha hs).trans high))

#print axioms calls_mono
#print axioms fixed_upper
#print axioms Upper.adaptive
#print axioms Upper.pair
#print axioms Upper.capped
#print axioms Upper.tiers
#print axioms Upper.cap

end Sample
end Uniform2752.TreeCost
