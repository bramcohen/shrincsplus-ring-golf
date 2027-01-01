# Local capacity for each winning probe

Continue [ProbeMass](ProbeMass2752.md) at b9df3398b in
Uniform2754.Menu.Transport.Probe. Each pair of neighboring points
may use a different matrix. All probabilities can be unnormalized.

```lean
variable {Y D : Type} [Fintype Y] [Fintype D] [DecidableEq D]

def CanMove (a b : Y → ℚ) (S T : Finset Y) : Prop :=
  ∃ F : Y → Y → ℚ, (∀ i j, 0 ≤ F i j) ∧
    (∀ i ∈ S, ∑ j, F i j = a i) ∧ (∀ j, ∑ i, F i j ≤ b j) ∧
    ∀ i ∈ S, ∀ j, 0 < F i j → j ∈ T

theorem CanMove.bound {a b : Y → ℚ} {S T : Finset Y} (h : CanMove a b S T) :
    ∑ i ∈ S, a i ≤ ∑ j ∈ T, b j

def requests (r : Y → Option (D × Label)) (j : D) (u : Label) :=
  univ.filter fun i => r i = some (j,u)

def part (a : Y → ℚ) (r : Y → Option (D × Label)) (j : D) (u : Label) :=
  ∑ i ∈ requests r j u, a i

def winningMass (x : D → Label) (c : ℚ) : Option (D × Label) → ℚ
  | none => 0
  | some (j,u) => if u = x j then c else 0

theorem winningPart (x : D → Label) (a : Y → ℚ) (r : Y → Option (D × Label)) :
    (∑ j, part a r j (x j)) = ∑ i, winningMass x (a i) (r i)

theorem livePart (a : Y → ℚ) (r : Y → Option (D × Label)) :
    (∑ j, ∑ u, part a r j u) = ∑ i, if (r i).isSome then a i else 0

theorem flow_average (E : D → Finset Label) (small : ∀ j, (E j).card ≤ 24)
    (K : (D → Label) → Y → ℚ) (r : (D → Label) → Y → Option (D × Label))
    (pos : ∀ x ∈ box E, ∀ i, 0 ≤ K x i)
    (flow : ∀ x ∈ box E, ∀ j u, u ∈ allowed E j →
      let y := Function.update x j u
      CanMove (K x) (K y) (requests (r x) j (x j)) (requests (r y) j (x j))) :
    (∑ x ∈ box E, weight E x * ∑ i, winningMass x (K x i) (r x i)) ≤
      (∑ x ∈ box E, weight E x * ∑ i, if (r x i).isSome then K x i else 0) * ceiling
```

For bound first restrict each winning row to T. Every omitted
entry is zero since positivity would put its column in T.
Exchange the two sums, enlarge each column to all rows and use
the column bound. No row equation for a losing source is used.

For both part identities expand the filter and sum over lifts
first. At none every summand is zero. At some (j,u), all other
indices vanish. At j the winning test is u = x j. For the live
sum the inner sum has just its u term. This works even if there
is no element of D. In particular no default query is required.
For flow_average apply mass_average to part at each point, using
nonnegativity on each filtered set and CanMove.bound for the
given matrix. Rewrite by the two identities. The required physical
matrix and class marginal equations remain independent obligations.
