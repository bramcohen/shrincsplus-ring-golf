import Uniform2754HighSourceOrbitRelay
import Alias29PinWidePart
import Alias29PinWideList
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
open Finset Contacts Cover PhysicalRanks Paired Paths
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
section
section
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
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

section
section
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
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

open scoped Classical
variable {I X : Type} [DecidableEq I]

def Pays (V : Finset I) (next : Finset I → ℚ) (price : ℚ) :=
  ∃ m : Finset I → ℚ,(∀ S ⊆ V,0 ≤ m S) ∧ 1 ≤ ∑ S∈V.powerset,m S ∧
    ∑ S∈V.powerset,m S*next S ≤ price

variable {V : Finset I} {next : Finset I → ℚ} {price : ℚ}

theorem aggregate (U : Finset X) (choice : X → Finset I) (m : X → ℚ)
    (small : ∀ i∈U,choice i ⊆ V) (nn : ∀ i∈U,0 ≤ m i)
    (enough : 1 ≤ ∑ i∈U,m i) (fee : ∑ i∈U,m i*next (choice i) ≤ price) :
    Pays V next price := by
  let f := fun S => ∑ i∈U with choice i=S,m i
  have mem : ∀ i∈U,choice i∈V.powerset := fun i hi => mem_powerset.mpr (small i hi)
  refine ⟨f,fun _ _ => sum_nonneg fun i hi => nn i (mem_filter.mp hi).1,?_,?_⟩
  · rw [←sum_fiberwise_of_maps_to mem] at enough
    exact enough
  rw [←sum_fiberwise_of_maps_to mem] at fee
  refine le_trans (le_of_eq ?_) fee
  apply sum_congr rfl
  intro S _
  rw [show f S = ∑ i∈U with choice i=S,m i from rfl,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

theorem single {S : Finset I} (sub : S ⊆ V) (pay : next S ≤ price) : Pays V next price := by
  apply aggregate ({()} : Finset Unit) (fun _ => S) (fun _ => 1)
  · exact fun _ _ => sub
  · simp
  · simp
  simpa using pay

theorem fractions (credit : I → ℕ) (target : ℕ) (pos : 0 < target)
    (enough : target ≤ ∑ i∈V,credit i)
    (pay : ∑ i∈V,min 1 ((credit i:ℚ)/target)*next {i} ≤ price) :
    Pays V next price := by
  apply aggregate V (fun i => {i}) (fun i => min 1 ((credit i:ℚ)/target))
  · exact fun _ hi => singleton_subset_iff.mpr hi
  · exact fun _ _ => le_min zero_le_one (by positivity)
  · apply Selection.fractional
    · exact_mod_cast pos
    · exact fun _ _ => by positivity
    exact_mod_cast enough
  exact pay
#print axioms fractions
#print axioms single
end

open scoped Classical
variable {I : Type} [DecidableEq I] {V G : Finset I} {target w limit : ℕ} {credit : I → ℕ}

def trimmed (V : Finset I) (credit : I → ℕ) (target : ℕ) :=
  target ≤ ∑ i∈V,credit i ∧ ∀ i∈V,(∑ j∈V,credit j) < target + credit i

theorem fromPart {t : I → Ticket} {s q z n : ℕ} {d : Fin 4}
    (part : Part s q z d n V t) :
    trimmed V (fun i => (t i).credit (depth s d n)) (goal q z s d n) := by
  rw [goalEq]
  exact ⟨part.1,fun i hi => (part.2 i hi).2.2.2⟩

theorem peel (h : trimmed V credit target) (maxCount : V.card ≤ limit)
    (sub : G ⊆ V) (same : ∀ i∈G,credit i=w) (pos : 0 < w) :
    G.card ≤ min limit ((target+w-1)/w) ∧
    (V \ G).card ≤ limit-G.card ∧
    trimmed (V \ G) credit (target-G.card*w) := by
  have eq : (∑ i∈V \ G,credit i)+G.card*w=∑ i∈V,credit i := by
    have a : ∑ i∈G,credit i=G.card*w := by rw [sum_congr rfl same,sum_const,smul_eq_mul]
    rw [←a,sum_sdiff sub]
  have first := h.1
  have len := card_le_card sub
  refine ⟨le_min (len.trans maxCount) ?_,?_,?_,?_⟩
  · rcases G.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp
    have z := h.2 i (sub hi)
    rw [same i hi] at z
    rw [Nat.le_div_iff_mul_le pos]
    omega
  · rw [card_sdiff_of_subset sub]
    omega
  · omega
  intro i hi
  have z := h.2 i (mem_sdiff.mp hi).1
  omega
#print axioms peel
#print axioms fromPart
end

section
open scoped Classical
variable {I : Type} [DecidableEq I] {V G : Finset I} {target limit : ℕ} {credit : I → ℕ}
    {next : Finset I → ℚ} {price : ℚ}

theorem attach (sub : G ⊆ V) (bill : Pays (V \ G) (fun S => next (G ∪ S)) price) :
    Pays V next price := by
  obtain ⟨m,pos,total,fee⟩ := bill
  apply aggregate (V \ G).powerset (fun S => G ∪ S) m _ _ total fee
  · exact fun S hs => union_subset sub ((mem_powerset.mp hs).trans sdiff_subset)
  exact fun S hs => pos S (mem_powerset.mp hs)

/-- Choices with exact groups can stop at any residual node for a fractional or free grant. -/
inductive Policy (credit : I → ℕ) (price : ℚ) :
    List ℕ → Finset I → ℕ → ℕ → (Finset I → ℚ) → Prop
  | grant {xs : List ℕ} {V : Finset I} {t l : ℕ} {f : Finset I → ℚ} : f ∅ ≤ price → Policy credit price xs V t l f
  | fraction {xs : List ℕ} {V : Finset I} {t l : ℕ} {f : Finset I → ℚ} : 0 < t →
      (∑ i∈V,min 1 ((credit i:ℚ)/t)*f {i}) ≤ price → Policy credit price xs V t l f
  | count {w : ℕ} {xs : List ℕ} {V : Finset I} {t l : ℕ} {f : Finset I → ℚ} : 0 < w →
      (∀ G ⊆ V,(∀ i∈G,credit i=w) → (∀ i∈V \ G,credit i≠w) →
        G.card ≤ min l ((t+w-1)/w) →
        Policy credit price xs (V \ G) (t-G.card*w) (l-G.card) (fun S => f (G ∪ S))) →
      Policy credit price (w::xs) V t l f

theorem replay {xs : List ℕ} (scheme : Policy credit price xs V target limit next)
    (h : trimmed V credit target) (maxCount : V.card ≤ limit) : Pays V next price := by
  induction scheme with
  | grant e => exact single (empty_subset _) e
  | fraction p fee => exact fractions credit _ p h.1 fee
  | @count w xs V t l f pos _ ih =>
    let G := V.filter fun i => credit i=w
    have sub : G ⊆ V := filter_subset _ _
    have same : ∀ i∈G,credit i=w := fun _ m => (mem_filter.mp m).2
    have off : ∀ i∈V \ G,credit i≠w := by
      intro i hi e
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,e⟩)
    obtain ⟨bound,size,trim⟩ := peel h maxCount sub same pos
    exact attach sub (ih G sub same off bound trim size)
#print axioms replay
end

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {a : I → Path} {w : Path}
    {R : Ranks I} {s q z : ℕ}

theorem block (hs : s+4 ≤ 36) (hq : Fintype.card I ≤ q) (v : Wave.valid q z)
    (e : ∀ d : Fin 4, Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)) ∨
      covered w a R (s+d.val))
    (cost : List (Fin 4) → Finset I → ℚ)
    (endCost : ∀ A,ready a w s [] A → 1 ≤ cost [] A)
    (skip : ∀ d ds A,ready a w s (d::ds) A → covered w a R (s+d.val) →
      cost ds A ≤ cost (d::ds) A)
    (charge : ∀ d ds A,ready a w s (d::ds) A → deficit a w R s d →
      ∀ V t,Disjoint A V → Part s q z d A.card V t →
      (∀ j ∈ V,(t j).keeps s (a j) w) →
      ∃ widths, Policy (fun i => (t i).credit (depth s d A.card)) (cost (d::ds) A)
        widths V (goal q z s d A.card) q (fun S => cost ds (A ∪ S))) :
    1 ≤ cost [0,1,2,3] (busy a w s) := by
  refine slots hs hq v e cost endCost skip ?_ [0,1,2,3] (by decide) _ (start a w s _)
  intro d ds A old free V t dis part keep
  obtain ⟨xs,plan⟩ := charge d ds A old free V t dis part keep
  exact replay plan (fromPart part) ((card_le_univ V).trans hq)
#print axioms block
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
