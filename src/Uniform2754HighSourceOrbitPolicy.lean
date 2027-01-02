import Uniform2754HighSourceOrbitCarry
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
open Finset Contacts Cover PhysicalRanks Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
section
section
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
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
