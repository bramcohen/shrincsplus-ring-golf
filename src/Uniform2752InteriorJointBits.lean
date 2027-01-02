import Uniform2752InteriorJointOrbit
import Uniform2752InteriorJointDark

/-! JointBits2752. Distinct strict-growth bits at the common target direction. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.GuardMask PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

private theorem newBit : ∀ i m : Fin 16, i.val ||| m.val ≠ i.val →
    ∃ d : Fin 4, i.val.testBit d.val = false ∧ m.val.testBit d.val = true := by
  decide +kernel

theorem scoreInjection {X : Type} {h : ℕ} (m : X → ℕ) (small : ∀ t, m t < 16)
    (w : Fin h → X) (i : ℕ) (hi : i < 16) (paid : score m i (List.ofFn w) = 1) :
    ∃ f : Fin h → Fin 4, Function.Injective f ∧
      ∀ j, i.testBit (f j).val = false ∧ (m (w j)).testBit (f j).val = true := by
  induction h generalizing i with
  | zero => exact ⟨Fin.elim0,(by intro j; exact Fin.elim0 j),fun j => Fin.elim0 j⟩
  | succ h ih =>
    rw [List.ofFn_succ,score] at paid
    split at paid
    · contradiction
    rename_i grow
    obtain ⟨d,unused,set⟩ := newBit ⟨i,hi⟩ ⟨m (w 0),small _⟩ grow
    have bound : i ||| m (w 0) < 2^4 := Nat.or_lt_two_pow hi (small _)
    obtain ⟨f,inj,bits⟩ := ih (fun j => w j.succ) _ bound paid
    have off (j : Fin h) :
        i.testBit (f j).val = false ∧ (m (w 0)).testBit (f j).val = false := by
      simpa [Nat.testBit_or] using (bits j).1
    have ne (j : Fin h) : d ≠ f j := by
      intro eq
      have clear := (off j).2
      rw [← eq] at clear
      exact Bool.false_ne_true (clear.symm.trans set)
    let p : Fin (h+1) → Fin 4 := Fin.cons d f
    refine ⟨p,?_,?_⟩
    · intro j l e
      cases j using Fin.cases <;> cases l using Fin.cases
      · rfl
      · exact (ne _ (by simpa [p] using e)).elim
      · exact (ne _ (by simpa [p] using e.symm)).elim
      · exact congrArg Fin.succ (inj (by simpa [p] using e))
    · intro j
      cases j using Fin.cases with
      | zero => simpa [p] using And.intro unused set
      | succ l => simpa [p] using And.intro (off l).1 (bits l).2

def maySupply (d : Fin 6) (u v : Bool) (i : Fin 4) : Prop :=
  ∃ e b : Bool,
    let m := step (distance6 d) e
    let p := step 0 u
    let opp := step 0 (!u)
    if i = 0 then step m b = step p (!v) ∨ step m (!b) = step p (!v)
    else if i = 1 then step m b = step p v ∨ step m (!b) = step p v
    else m = opp ∨ step (distance6 d) (!e) = opp ∨
      Contacts.Pair m (step opp (decide (i = 3)))

def Feasible (o : Offsets) : Prop :=
  ∃ u v : Bool, ∃ f : Fin o.1.val → Fin 4, Function.Injective f ∧
    ∀ j, maySupply (o.2 j) u v (f j)

theorem outerPossible (t x : Column) (d : Fin 6) (i : Fin 4)
    (bit : (outerMask t (d,x)).testBit i.val = true) : maySupply d t.1 t.2.1 i := by
  unfold outerMask at bit
  rw [testBit_mask,decide_eq_true_eq] at bit
  refine ⟨x.1,x.2.1,?_⟩
  simp only [Masks.supplies,GuardS,GuardT,GuardR,GuardX,End.leaf,End.sib,End.mid,
    End.opp,realize] at bit
  dsimp only
  split_ifs at * <;> tauto

theorem countFeasible (n : ℕ) (o : Offsets) (pos : 0 < orderedCount n o.2) :
    Feasible o := by
  unfold orderedCount at pos
  obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
  obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero ht
  obtain ⟨w,_,hw⟩ := exists_ne_zero_of_sum_ne_zero hv
  have hit := scoreBinary (outerMask t) (List.ofFn (fun i => (o.2 i,w i)))
    (orTuple (centerMask t) v)
  have start := orTuple_lt (centerMask t) (fun _ => mask_lt _ _) v
  obtain ⟨f,inj,ok⟩ := scoreInjection (outerMask t) (fun _ => mask_lt _ _)
    (fun i => (o.2 i,w i)) _ start (hit.resolve_left hw)
  exact ⟨t.1,t.2.1,f,inj,fun j => outerPossible t (w j) (o.2 j) _ (ok j).2⟩

variable {k : Fin 3} {q : ℕ} {c : Case} {u : Trace11} {S : Source k q}
  {w : Weight} {g : ℕ → ℚ}

theorem impossibleWord (S : Source k q) (c : Case) (u : Trace11)
    (initial : Finset (Fin q)) (o : Offsets) (bad : ¬Feasible o) :
    normalized k (pairDraw S.family c u (initial,o)) = 0 := by
  have zero : ∀ a r, pairDraw S.family c u (initial,o) a r = 0 := by
    intro a r
    unfold pairDraw
    refine sum_eq_zero fun x hx => ?_
    obtain ⟨mem,pair⟩ := mem_filter.mp hx
    have h := orderPositive (c := c) S (mem_filter.mp mem).2
    rw [pair] at h
    exact (bad (countFeasible _ o h)).elim
  simp only [normalized,avg,zero,sum_const_zero,zero_div,zero_mul]

def BitTests (S : Source k q) (c : Case) (u : Trace11) (g : ℕ → ℚ) (w : Weight) : Prop :=
  (∀ i, 0 ≤ rowPrice k q u g w i) ∧
  ∀ initial ∈ powersetCard u.1.2.2.1.val (univ : Finset (Fin q)), ∀ d : Pattern,
    let o := repAt (finalState u).2.2.1.val d
    Feasible o → normalized k (pairDraw S.family c u (initial,o)) ≤
      allowance k q u g o * ∏ i, rowPrice k q u g w i

theorem bitTests_iff (hg : ∀ f, 0 ≤ g f) :
    BitTests S c u g w ↔ ScalarQuote S c u g w := by
  rw [orbit_iff hg]
  constructor
  · rintro ⟨nn,tests⟩
    refine ⟨nn,fun initial hi d => ?_⟩
    let o := repAt (finalState u).2.2.1.val d
    by_cases h : Feasible o
    · exact tests initial hi d h
    dsimp only
    rw [impossibleWord S c u initial _ h]
    exact mul_nonneg (allowancePos hg _) (prod_nonneg fun i _ => nn i)
  · rintro ⟨nn,tests⟩
    exact ⟨nn,fun initial hi d _ => tests initial hi d⟩

#print axioms scoreInjection
#print axioms outerPossible
#print axioms countFeasible
#print axioms impossibleWord
#print axioms bitTests_iff
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
