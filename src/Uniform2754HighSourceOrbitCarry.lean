import Uniform2754HighSourceOrbitRelay
import Alias29PinWidePart
import Alias29PinWideList
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
open Finset Contacts Cover PhysicalRanks Paired Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
section
def allowance (q z t : ℕ) :=
  if t ≤ 34 then (Wave.residual q z t 11 1024+1)/2 else Wave.residual q z t 10 512

def goal (q z s : ℕ) (d : Fin 4) (n : ℕ) :=
  let J := depth s d n
  let step := 2^(9-J)
  512-allowance q z (s+d.val+1)-step*q-(2^(d.val+1)-step)*n

theorem goalEq (q z s : ℕ) (d : Fin 4) (n : ℕ) :
    goal q z s d n = invoice q z s d n := by
  unfold goal invoice demand allowance
  dsimp only
  split <;> simp [Wave.longGoal,Wave.threshold,mul_comm]

variable {I : Type} [Fintype I] [DecidableEq I] {a : I → Path} {w : Path}
    {R : Ranks I} {s q z : ℕ} {d : Fin 4}

theorem physical (hs : s+4 ≤ 36) (hq : Fintype.card I ≤ q) (v : Wave.valid q z)
    (e : Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)))
    (free : ¬covered w a R (s+d.val))
    (A : Finset I) (paid : ∀ i ∈ A,exposed (a i) w s d)
    (positive : 0 < goal q z s d A.card) :
    ∃ V t,Disjoint A V ∧ Part s q z d A.card V t ∧
      (∀ i ∈ V,(t i).keeps s (a i) w) ∧
      1 ≤ ∑ i∈V,min 1 (((t i).credit (depth s d A.card):ℚ)/goal q z s d A.card) := by
  obtain ⟨V,t,dis,h,keeps⟩ := selectPart hs hq v e free A paid
  refine ⟨V,t,dis,h,keeps,?_⟩
  apply Reentry.Partial.Flex.Wide.Selection.fractional
  · exact_mod_cast positive
  · exact fun _ _ => by positivity
  rw [goalEq]
  have b : invoice q z s d A.card ≤ ∑ i∈V,(t i).credit (depth s d A.card) := h.1
  exact_mod_cast b
#print axioms goalEq
#print axioms physical
end

variable {I : Type} [Fintype I] [DecidableEq I] {a : I → Path} {w : Path}
    {R : Ranks I} {s q z : ℕ} {d : Fin 4}
def ready (a : I → Path) (w : Path) (s : ℕ) (ds : List (Fin 4)) (A : Finset I) :=
  busy a w s ⊆ A ∧ ∀ d∈ds,∀ j∈A,exposed (a j) w s d

theorem start (a : I → Path) (w : Path) (s : ℕ) (ds : List (Fin 4)) :
    ready a w s ds (busy a w s) :=
  ⟨Subset.rfl,fun _ _ _ h => Or.inl (mem_filter.mp h).2⟩

theorem descend {ds : List (Fin 4)} {A V : Finset I} {t : I → Ticket}
    (old : ready a w s (d::ds) A)
    (prior : ∀ e∈ds,d.val<e.val)
    (dis : Disjoint A V)
    (part : Part s q z d A.card V t)
    (keep : ∀ i∈V,(t i).keeps s (a i) w)
    (S : Finset I) (sub : S ⊆ V) :
    ready a w s ds (A ∪ S) ∧
      Disjoint A S ∧ (A ∪ S).card=A.card+S.card ∧
      ∀ i∈S,Models (a i) w s .dark ∧ (t i).keeps s (a i) w ∧ (t i).d=d := by
  have sep := dis.mono_right sub
  refine ⟨⟨old.1.trans subset_union_left,?_⟩,sep,card_union_of_disjoint sep,?_⟩
  · intro e he j hj
    rcases mem_union.mp hj with h|h
    · exact old.2 e (List.mem_cons_of_mem _ he) j h
    apply earlier (t:=t j) _ (keep j (sub h))
    rw [(part.2 j (sub h)).1]
    exact prior e he
  intro i hi
  refine ⟨?_,keep i (sub hi),(part.2 i (sub hi)).1⟩
  by_contra bad
  exact disjoint_left.mp sep (old.1 (mem_filter.mpr ⟨mem_univ _,bad⟩)) hi

theorem slots (hs : s+4 ≤ 36) (hq : Fintype.card I ≤ q) (v : Wave.valid q z)
    (e : ∀ d : Fin 4, Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)) ∨
      covered w a R (s+d.val))
    (cost : List (Fin 4) → Finset I → ℚ)
    (endCost : ∀ A,ready a w s [] A → 1 ≤ cost [] A)
    (skip : ∀ d ds A,ready a w s (d::ds) A → covered w a R (s+d.val) →
      cost ds A ≤ cost (d::ds) A)
    (charge : ∀ d ds A,ready a w s (d::ds) A → deficit a w R s d →
      ∀ V t,Disjoint A V → Part s q z d A.card V t →
      (∀ j ∈ V,(t j).keeps s (a j) w) →
      ∃ m : Finset I → ℚ,(∀ S ⊆ V,0 ≤ m S) ∧ 1 ≤ ∑ S∈V.powerset,m S ∧
        ∑ S∈V.powerset,m S*cost ds (A ∪ S) ≤ cost (d::ds) A)
    (ds : List (Fin 4)) (sort : ds.Pairwise (fun i j => i.val < j.val)) (A : Finset I)
    (old : ready a w s ds A) : 1 ≤ cost ds A := by
  induction ds generalizing A with
  | nil => exact endCost A old
  | cons d ds ih =>
    obtain ⟨prior,rest⟩ := List.pairwise_cons.mp sort
    by_cases h : covered w a R (s+d.val)
    · exact (ih rest A ⟨old.1,fun i hi => old.2 i (List.mem_cons_of_mem _ hi)⟩).trans
        (skip d ds A old h)
    obtain ⟨V,t,dis,part,keep⟩ := selectPart hs hq v ((e d).resolve_right h) h A
      (old.2 d List.mem_cons_self)
    obtain ⟨m,nn,full,paid⟩ := charge d ds A old h V t dis part keep
    refine full.trans (le_trans (sum_le_sum ?_) paid)
    intro S hS
    have sub := mem_powerset.mp hS
    exact le_mul_of_one_le_right (nn S sub)
      (ih rest (A ∪ S) (descend old prior dis part keep S sub).1)
#print axioms descend
#print axioms slots
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
