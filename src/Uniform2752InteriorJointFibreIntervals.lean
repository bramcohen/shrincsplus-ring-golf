import Uniform2752InteriorJointRecordEncoder
import Uniform2752InteriorJointWordCover
import Uniform2752InteriorJointIntervalMean
import Uniform2752InteriorJointRankProduct

/-! JointFibreIntervals2752. Concrete `[0, 45)` `Intervals.sep` constructors,
concrete `vectors` bound on `groupDraw concreteEnc termPiece`, `ownerCancel`,
and 11-block `rankProduct` factorization for `6.2.2.10`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch Law Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000

variable {k : Fin 3} {q : ℕ}

/-- Concrete chronological `[0, 45)` interval partition (`Intervals.sep`) from
per-label non-overlapping intervals `[start i, stop i) ⊆ [0, 45)`. -/
def chronoIntervals {J : Type} [Fintype J]
    (label : J → Fin q) (start stop : J → ℕ)
    (ordered : ∀ i, start i ≤ stop i) (bound : ∀ i, stop i ≤ 45)
    (disjoint : ∀ i j, i ≠ j → label i = label j → stop i ≤ start j ∨ stop j ≤ start i) :
    Intervals J (Fin q) 45 where
  label := label
  start := start
  len i := stop i - start i
  stop i := by have := ordered i; have := bound i; omega
  sep i j ne same := by
    have hi := ordered i
    have hj := ordered j
    rcases disjoint i j ne same with h | h <;> [left; right] <;> omega

/-- Concrete single-bit `[0, 45)` interval partition for a finite set `S` of
`(label, date)` turn checks (`[d, d+1)`). -/
def turnIntervals (S : Finset (Fin q × Fin 45)) :
    Intervals { p : Fin q × Fin 45 // p ∈ S } (Fin q) 45 :=
  chronoIntervals (fun p => p.val.1) (fun p => p.val.2.val) (fun p => p.val.2.val + 1)
    (fun _ => Nat.le_succ _) (fun p => p.val.2.isLt)
    (fun i j ne same => by
      have hne : i.val.2.val ≠ j.val.2.val := by
        intro eq
        exact ne (Subtype.ext (Prod.ext same (Fin.ext eq)))
      omega)

/-- Relate `centersAt k a r 0 = I` on `(a, r) = (splitAll k q).symm (o, x, r_vec)`
to the `Outside` owner membership condition `∀ l, (o.1 l).1.1 = o.2.1.1 ↔ l ∈ I`. -/
theorem splitAll_centers_iff (I : Finset (Fin q))
    (o : Outside k q) (x : Fin q → Vector11) (r_vec : Vector11) :
    let p := (splitAll k q).symm (o, x, r_vec)
    centersAt k p.1 p.2 0 = I ↔ ∀ l, (o.1 l).1.1 = o.2.1.1 ↔ l ∈ I := by
  intro p
  rw [startsSite k p.1 p.2]
  have hown_r : Event.owner k p.2 = o.2.1.1 := by
    change (draw k ((splitVector k).symm (o.2, r_vec))).1.1 = o.2.1.1
    simp [splitVector]
  have hown_a : ∀ l, Event.owner k (p.1 l) = (o.1 l).1.1 := fun l => by
    change (draw k ((splitVector k).symm (o.1 l, x l))).1.1 = (o.1 l).1.1
    simp [splitVector]
  constructor
  · intro h l
    have hm : l ∈ Boundary.centerSet (Event.owner k p.2) (splitStarts k q p.1).1 ↔ l ∈ I := by
      rw [h]
    simpa [Boundary.centerSet, splitStarts, hown_r, hown_a] using hm
  · intro h
    ext l
    simpa [Boundary.centerSet, splitStarts, hown_r, hown_a] using h l

/-- Concrete `vectors` domination on `groupDraw (concreteEnc ...) (termPiece ...) ⟨v, x⟩`:
automatically discharges `o.2.1 = v.core` (via `concreteEncoder_core`) and
`∀ l, (o.1 l).1.1 = v.core.1 ↔ l ∈ z.1` (via `concreteEncoder.initialOff` + `splitAll_centers_iff`). -/
theorem concreteGroupVectors {lo : 4 ≤ q} {hi : q ≤ 28} {menu : Finset Arc → ℕ}
    {c : Case} {u : Trace11} {z : Finset (Fin q) × Offsets}
    {t : Columns (finalState u).2.2.1.val z.2}
    (v : OuterKey k) (xf : OccurrenceFiber q z.2 v)
    {J : Type} [Fintype J] (D : Intervals J (Fin q) 45)
    (W : ∀ i, Fin (Event.width k) → Bits (D.len i) → Prop)
    (a_const : ℚ) (ha : 0 ≤ a_const)
    {T : Fin 11 → Type} [∀ i, Fintype (T i)]
    (label : Outside k q → ∀ i, T i → Fin q)
    (test : ∀ i, Digit i → (T i → Digit i) → ℚ)
    (nn : ∀ i d vec, 0 ≤ test i d vec)
    (pieceBound : ∀ (o : Outside k q) (xv : Fin q → Vector11) (rv : Vector11)
      (idx : RosterFor q u z.2 × TermIndex q),
      let p := (splitAll k q).symm (o, xv, rv)
      concreteEnc k q u z.2 p.1 p.2 idx = ⟨v, xf⟩ →
      termPiece k lo hi menu c u z t p.1 p.2 idx ≠ 0 →
      (∀ i, W i (o.1 (D.label i)).1.1 (tapePiece D o i)) ∧
      termPiece k lo hi menu c u z t p.1 p.2 idx ≤
        (∏ i, test i (rv i) (fun b => xv (label o i b) i)) * a_const) :
    ∀ o xv rv,
      Function.uncurry
        (groupDraw (concreteEnc k q u z.2) (termPiece k lo hi menu c u z t) ⟨v, xf⟩)
        ((splitAll k q).symm (o, xv, rv)) ≤
      (∏ i, test i (rv i) (fun b => xv (label o i b) i)) * wordRest z.1 v.core D W a_const o := by
  intro o xv rv
  set p := (splitAll k q).symm (o, xv, rv) with hp
  by_cases h0 : groupDraw (concreteEnc k q u z.2) (termPiece k lo hi menu c u z t) ⟨v, xf⟩ p.1 p.2 = 0
  · change groupDraw (concreteEnc k q u z.2) (termPiece k lo hi menu c u z t) ⟨v, xf⟩ p.1 p.2 ≤ _
    rw [h0]
    refine mul_nonneg (prod_nonneg fun i _ => nn i _ _) ?_
    unfold wordRest
    split
    · exact ha
    · exact le_rfl
  · obtain ⟨idx, hEnc, hPieceNz, hEq⟩ :=
      (concreteEncoder k lo hi menu c u z t).support ⟨v, xf⟩ p.1 p.2 h0
    have hcore : o.2.1 = v.core := by
      have hc := concreteEncoder_core v xf p.1 p.2 h0
      have hsp : (splitAll k q p).1 = o := by
        rw [hp]
        exact congrArg Prod.fst ((splitAll k q).apply_symm_apply (o, xv, rv))
      simpa [hsp] using hc
    have hcent : centersAt k p.1 p.2 0 = z.1 := by
      by_contra hoff
      exact h0 ((concreteEncoder k lo hi menu c u z t).initialOff ⟨v, xf⟩ p.1 p.2 hoff)
    have hown : ∀ l, (o.1 l).1.1 = v.core.1 ↔ l ∈ z.1 := by
      have hc := (splitAll_centers_iff z.1 o xv rv).mp hcent
      simpa [hcore] using hc
    obtain ⟨hW, hle⟩ := pieceBound o xv rv idx hEnc hPieceNz
    change groupDraw (concreteEnc k q u z.2) (termPiece k lo hi menu c u z t) ⟨v, xf⟩ p.1 p.2 ≤ _
    rw [hEq]
    have hpass : passesWords z.1 v.core D W o := ⟨hcore, hown, hW⟩
    simpa [wordRest, hpass] using hle

/-- Concrete `startMean` bound on `groupDraw concreteEnc termPiece ⟨v, xf⟩` via
`concreteGroupVectors` + `wordMean` (`wordCover` + `intervalMean` + `ownerCancel`). -/
theorem concreteGroupMean {lo : 4 ≤ q} {hi : q ≤ 28} {menu : Finset Arc → ℕ}
    {c : Case} {u : Trace11} {z : Finset (Fin q) × Offsets}
    {t : Columns (finalState u).2.2.1.val z.2}
    (v : OuterKey k) (xf : OccurrenceFiber q z.2 v)
    {J : Type} [Fintype J] (D : Intervals J (Fin q) 45)
    (W : ∀ i, Fin (Event.width k) → Bits (D.len i) → Prop)
    (a_const : ℚ) (ha : 0 ≤ a_const)
    {T : Fin 11 → Type} [∀ i, Fintype (T i)]
    (label : Outside k q → ∀ i, T i → Fin q)
    (inj : ∀ o i, Function.Injective (label o i))
    (test : ∀ i, Digit i → (T i → Digit i) → ℚ)
    (nn : ∀ i d vec, 0 ≤ test i d vec)
    (pieceBound : ∀ (o : Outside k q) (xv : Fin q → Vector11) (rv : Vector11)
      (idx : RosterFor q u z.2 × TermIndex q),
      let p := (splitAll k q).symm (o, xv, rv)
      concreteEnc k q u z.2 p.1 p.2 idx = ⟨v, xf⟩ →
      termPiece k lo hi menu c u z t p.1 p.2 idx ≠ 0 →
      (∀ i, W i (o.1 (D.label i)).1.1 (tapePiece D o i)) ∧
      termPiece k lo hi menu c u z t p.1 p.2 idx ≤
        (∏ i, test i (rv i) (fun b => xv (label o i b) i)) * a_const) :
    startMean k z.1
        (groupDraw (concreteEnc k q u z.2) (termPiece k lo hi menu c u z t) ⟨v, xf⟩) ≤
      wordConstant z.1 v.core D W a_const / ((16 * 2 ^ k.val : ℚ) * 2 ^ 44) *
        (∏ l, firstFactor z.1 v.core (wordFactor D W) l) *
        ∏ i, avg (fun vec : T i → Digit i => avg (fun d => test i d vec)) :=
  wordMean z.1 v.core D W
    (groupDraw (concreteEnc k q u z.2) (termPiece k lo hi menu c u z t) ⟨v, xf⟩)
    (fun a' r' hoff => (concreteEncoder k lo hi menu c u z t).initialOff ⟨v, xf⟩ a' r' hoff)
    a_const label inj test nn
    (concreteGroupVectors v xf D W a_const ha label test nn pieceBound)

/-- 11-block shared-target rank factorization wrapper around `Sites.rankProduct`. -/
theorem fibreRankFactor (a : Bucket q) (r : Ticket)
    (xs : ∀ b : Fin 11, List (BlockNames k a r (4 * b.val)))
    (nd : ∀ b, (xs b).Nodup) (full : ∀ b u, u ∈ xs b)
    (F : Fin 11 → Uniform2752InteriorBandCore.Exact.Atom → ℚ) :
    avg (fun v : Fin q → Vector11 => avg (fun w : Vector11 =>
      ∏ b : Fin 11, dayMass k a r b *
        F b (blockAtom k (fun i => rerank k (a i) (v i)) (rerank k r w) b))) =
      ∏ b : Fin 11, avg (fun y : BlockNames k a r (4 * b.val) → Digit b =>
        avg (fun t => vectorTest k a r b (xs b) (F b) t y)) :=
  Sites.rankProduct k a r xs nd full F

#print axioms chronoIntervals
#print axioms turnIntervals
#print axioms splitAll_centers_iff
#print axioms concreteGroupVectors
#print axioms concreteGroupMean
#print axioms fibreRankFactor
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
