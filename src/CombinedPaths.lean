import Trial
namespace Short2755.Primary.Combination
open ShrincsGolfCandidate.CodeW Finset Windows Credit Pooled Exit Continuation Coverage Flex EndPairs
set_option maxHeartbeats 4000000
variable {U : ℕ}

noncomputable def early (p : Pth U) (c : ℕ → Pth U → ℚ) :=
  ∑ k ∈ Ico 2 11, Deep.piece p (c k) k

-- c may already average over histories. The residual keeps every omitted contribution.
open scoped Classical in
theorem mixedSplit (p : Pth U) (f : Pth U → ℚ) (c : ℕ → Pth U → ℚ) :
    (∑ q ∈ univ.filter (fun q => ¬samePrefix p q), f q) =
      Deep.piece p f 12 + (Deep.piece p f 11 + early p c +
        early p (fun k q => f q - c k q)) +
      (∑ q ∈ univ.filter (fun q => ¬Deep.before p q 2), f q) := by
  have h : early p c + early p (fun k q => f q - c k q) =
      ∑ k ∈ Ico 2 11, Deep.piece p f k := by
    unfold early
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    unfold Deep.piece
    rw [← sum_add_distrib]
    simp
  rw [Deep.allSplits p f 2 (by decide),
    show Ico 2 13 = insert 12 (insert 11 (Ico 2 11)) by decide,
    sum_insert (by decide), sum_insert (by decide)]
  linarith only [h]

open scoped Classical in
theorem fullSplit (p : Pth U) (f : Pth U → ℚ) (c : ℕ → Pth U → ℚ) :
    (∑ q : Pth U, f q) =
      Deep.piece p f 12 + (Deep.piece p f 11 + early p c +
        early p (fun k q => f q - c k q)) +
      (∑ q ∈ univ.filter (fun q => ¬Deep.before p q 2), f q) +
      f p + (∑ b ∈ group (last p) 1, f (changeLast p b)) +
      (∑ b ∈ group (last p) 2, f (changeLast p b)) +
      (∑ b ∈ group (last p) 3, f (changeLast p b)) := by
  rw [EndPairs.partition p f, mixedSplit p f c]

-- For fixed incoming history, the phase distribution may be arbitrary.
-- Each coefficient may even attain its maximum at a different phase.
theorem phaseEnvelope {P J : Type} [Fintype P] [Fintype J]
    (law : P → ℚ) (cost bound : J → ℚ) (coeff : P → J → ℚ)
    (nonneg : ∀ p, 0 ≤ law p) (norm : ∑ p, law p = 1)
    (prices : ∀ j, 0 ≤ cost j) (cap : ∀ p j, coeff p j ≤ bound j) :
    (∑ p, law p * ∑ j, coeff p j * cost j) ≤ ∑ j, bound j * cost j := by
  calc
    _ ≤ ∑ p, law p * ∑ j, bound j * cost j := by
      apply sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (cap p j) (prices j)) (nonneg p)
    _ = _ := by rw [← sum_mul, norm, one_mul]

structure Limits (m a b c missing tail : ℚ) : Prop where
  last : a ≤ 5/10000*m
  eleven : b ≤ 20/100000*m
  tracked : c ≤ 8/100000*m
  omitted : missing ≤ 22/100000*m
  top : tail ≤ 2/1000*m

theorem fits {w : Row} (hw : w ∈ tightTable) {a b c missing tail : ℚ}
    (h : Limits (part true w).m a b c missing tail) :
    a + (b + c + missing) + tail ≤ EndPairs.room w := by
  apply Deep.plan w hw _ _ _ h.last _ h.top
  linarith only [h.eleven,h.tracked,h.omitted]

structure Inputs (w : Row) (r : Raw) (x : Costs) (a b c missing tail : ℚ) : Prop where
  mean : (r.norm 0).m ≤ (part false w).m + measured w + extra w
  high : (r.norm 0).u ≤ (Flex.t w).u
  fire : (r.norm 0).f ≤ (Flex.t w).f
  heavy : 0 ≤ (r.norm 0).h ∧ (r.norm 0).h ≤ (r.norm 0).m
  lower : (r.norm 0).h ≤ payAll r
  accounting : payAll r ≤ inactive w + MorePairs.charge w/(4*d .equal) +
    twoCost w + x.total + (a + (b + c + missing) + tail)
  diag : x.diag ≤ (goal w).diag * (part true w).m
  sibling : x.sibling ≤ (goal w).sibling * (part true w).m
  cousins : x.cousins ≤ (goal w).cousins * (part true w).m
  branches : x.branches ≤ (goal w).branches * (part true w).m
  limits : Limits (part true w).m a b c missing tail

theorem toPending {w : Row} (hw : w ∈ tightTable) {r : Raw} {x : Costs}
    {a b c missing tail : ℚ} (h : Inputs w r x a b c missing tail) : Flex.Pending w r :=
  EndPairs.toPending (x := x) (rest := a + (b + c + missing) + tail)
    ⟨h.mean,h.high,h.fire,h.heavy,h.lower,h.accounting,h.diag,h.sibling,
      h.cousins,h.branches,fits hw h.limits⟩
#print axioms phaseEnvelope
#print axioms fullSplit
#print axioms mixedSplit
#print axioms fits
#print axioms toPending
end Short2755.Primary.Combination
