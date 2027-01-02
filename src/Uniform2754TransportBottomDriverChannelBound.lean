import Uniform2754TransportBottomDriverFiber
import Uniform2754TransportBottomDriverPlanEq
namespace Uniform2754.Menu.Transport.QueueSite.Layout
noncomputable section
set_option exponentiation.threshold 550
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
section
open Finset
open scoped Classical
theorem weighted_mean {I D : Type} [DecidableEq I] (ix : Finset D)
    (all : Finset I) (piece : D → Finset I) (s : Finset I)
    (cover : all = ix.biUnion piece)
    (dis : ∀ x y, x ≠ y → Disjoint (piece x) (piece y))
    (nonempty : (all ∩ s).Nonempty)
    (p : D → ℚ) (law : ∀ x ∈ ix, ((piece x ∩ s).card : ℚ) / (all ∩ s).card = p x)
    (f : I → ℚ) (g : D → ℚ) (cap : ℚ)
    (upper : ∀ x ∈ ix, (∑ i ∈ piece x ∩ s, f i) ≤ ((piece x ∩ s).card : ℚ) * g x)
    (price : (∑ x ∈ ix, p x * g x) ≤ cap) :
    (∑ i ∈ all ∩ s, f i) ≤ cap * (all ∩ s).card := by
  have split : all ∩ s = ix.biUnion (fun x => piece x ∩ s) := by
    rw [cover]
    ext i
    simp only [mem_inter,mem_biUnion]
    grind
  have dj : Set.PairwiseDisjoint (↑ix : Set D) (fun x => piece x ∩ s) :=
    fun x _ y _ h => (dis x y h).mono inter_subset_left inter_subset_left
  have pos : (0 : ℚ) < (all ∩ s).card := Nat.cast_pos.mpr (card_pos.mpr nonempty)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right price pos.le)
  conv_lhs => rw [split,sum_biUnion dj]
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  refine le_trans (upper x hx) ?_
  rw [←law x hx,mul_right_comm,div_mul_cancel₀ _ pos.ne']

theorem fiber_mean {D I C : Type} [DecidableEq (C → Answer)] [Fintype I] [DecidableEq I]
    (ix : Finset D) (all : Finset (C → Answer)) (piece : D → Finset (C → Answer))
    (s : Finset (C → Answer)) (cover : all = ix.biUnion piece)
    (dis : ∀ x y, x ≠ y → Disjoint (piece x) (piece y))
    (nonempty : (all ∩ s).Nonempty) (p : D → ℚ)
    (law : ∀ x ∈ ix, ((piece x ∩ s).card : ℚ) / (all ∩ s).card = p x)
    (key : D → I → C) (inj : ∀ x ∈ ix, Function.Injective (key x))
    (stable : ∀ x ∈ ix, Fiber.Stable (key x) (piece x ∩ s))
    (f : (C → Answer) → ℚ) (g : Fiber.Coins I → D → ℚ) (cap : ℚ)
    (upper : ∀ x ∈ ix, ∀ U ∈ piece x ∩ s, ∀ d ∈ Fiber.pool I,
      Fiber.Kept (key x) U d → f U ≤ g d x)
    (price : ∀ d ∈ Fiber.pool I, (∑ x ∈ ix, p x * g d x) ≤ cap) :
    (∑ i ∈ all ∩ s, f i) ≤ cap * (all ∩ s).card := by
  apply weighted_mean ix all piece s cover dis nonempty p law f
    (fun x => (∑ d ∈ Fiber.pool I, g d x) / (Fiber.pool I).card) cap
  · exact fun x hx => Fiber.average (key x) (inj x hx) _ (stable x hx) f _ (upper x hx)
  simp only [← mul_div_assoc,mul_sum]
  rw [← sum_div,div_le_iff₀ Fiber.pool_pos,sum_comm]
  refine le_trans (sum_le_sum price) ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
#print axioms fiber_mean
end

open scoped Classical
open Finset
section
variable {K A : Type} [Fintype K] [DecidableEq K] (w : Layout K) (a : K → Accepted)
    (u : Setup K A) (x : K × Coord → Label)

def Mids := {o : Output K // examined a o ∧ middle o}

def channelKey (i : Mids a) := (w.build a u).cell x (w.read i.val)

theorem channel_injective (hx : x ∈ box (w.build a u).excluded) :
    Function.Injective (w.channelKey a u x) := by
  intro i j he
  exact Subtype.ext (w.no_alias u (((w.build a u).clean x).mpr hx)
    i.property.1 j.property.1 (congrArg Fin.val he))

@[instance_reducible]
def indexed : Fintype (Mids a) :=
  Fintype.ofInjective _ (w.channel_injective a u _ (admitted _))

def retainedDraw (d : Fiber.Coins (Mids a)) (o : Output K) (l : Label) : Extra :=
  if e : examined a o ∧ middle o then extra (d (⟨o,e⟩,l)) else extra 0

set_option linter.constructorNameAsVariable false in
theorem channel_stable (hx : x ∈ box (w.build a u).excluded) (s : Finset Table)
    (outside : MeasurableOn (fun k => ¬LocalKey k) s) :
    Fiber.Stable (w.channelKey a u x) (w.part a u x ∩ s) := by
  intro T hT d hd
  simp only [mem_inter,part,mem_filter,mem_univ,true_and] at hT ⊢
  let k := w.channelKey a u x
  have same (r) : w.reducedAt a u x (Fiber.replace k T d) r = w.reducedAt a u x T r :=
    Fiber.reduced k (w.channel_injective a u x hx) T d hd _
  refine ⟨⟨fun j => (same _).trans (hT.1.1 j),?_⟩,?_⟩
  · intro r hr
    rw [same]
    exact hT.1.2 r hr
  · have e : ∀ i, ¬LocalKey i → T i = Fiber.replace k T d i := by
      intro i hi
      symm
      apply Fiber.off_key
      rintro ⟨j,rfl⟩
      exact hi (cell_local _ _ _)
    have h := outside T (Fiber.replace k T d) e
    exact h.mp hT.2

#print axioms channel_stable
end

variable {K A : Type} [Fintype K] [DecidableEq K] (w : Layout K)
    (a : K → Accepted) (u : Setup K A) (s : Finset Table)
    (f : Table → ℚ) (cap : ℚ)

def FiberPrice : Prop :=
  letI := w.indexed a u
  let E := (w.build a u).excluded
  ∃ fee : Fiber.Coins (Mids a) → (K × Coord → Label) → ℚ,
    (∀ x ∈ box E, ∀ U ∈ w.part a u x ∩ s, ∀ d ∈ Fiber.pool (Mids a),
      Fiber.Kept (w.channelKey a u x) U d → f U ≤ fee d x) ∧
    ∀ d ∈ Fiber.pool (Mids a), (∑ x ∈ box E, Probe.weight E x * fee d x) ≤ cap

set_option linter.constructorNameAsVariable false in
theorem channel_bound
    (outside : MeasurableOn (fun k => ¬LocalKey k) s)
    (base : ∀ x y, u.base x = u.base y)
    (hn : (w.event a u ∩ s).Nonempty)
    (law : ∀ x ∈ box (w.build a u).excluded,
      ((w.part a u x ∩ s).card : ℚ) / (w.event a u ∩ s).card =
        Probe.weight (w.build a u).excluded x)
    (price : w.FiberPrice a u s f cap) :
    (∑ T ∈ w.event a u ∩ s, f T) ≤ cap * (w.event a u ∩ s).card := by
  let := w.indexed a u
  obtain ⟨fee,upper,paid⟩ := price
  refine fiber_mean (C:=Cell) (I:=Mids a) (box (w.build a u).excluded) (w.event a u) (w.part a u) s rfl (w.part_disjoint a u base) hn
    _ law (w.channelKey a u) (w.channel_injective a u)
    ?_ f fee cap upper paid
  intro x hx T hT d hd
  simp only [mem_inter,part,mem_filter,mem_univ,true_and] at hT ⊢
  let k := w.channelKey a u x
  have same (r) : w.reducedAt a u x (Fiber.replace k T d) r = w.reducedAt a u x T r :=
    Fiber.reduced k (w.channel_injective a u x hx) T d hd _
  refine ⟨⟨fun j => (same _).trans (hT.1.1 j),?_⟩,?_⟩
  · intro r hr
    rw [same]
    exact hT.1.2 r hr
  · have e : ∀ i, ¬LocalKey i → T i = Fiber.replace k T d i := by
      intro i hi
      symm
      apply Fiber.off_key
      rintro ⟨j,rfl⟩
      exact hi (cell_local _ _ _)
    have h := outside T (Fiber.replace k T d) e
    exact h.mp hT.2

variable {S : Type} (b : Base) (d : Driver K S) (z : S) (n : ℕ)
    (choose : S → K → Half × Half) (again : List K) (fs : List (Visit w))
    (accept : Cursor K S → Prop)

def ChannelPriced : Prop :=
  ∀ T ∈ s, ∀ out, accept out → ∀ g : w.Complete b T d z n out choose,
    w.FiberPrice (w.menus b T d g) (w.summary b T d g again fs) s f cap

set_option linter.constructorNameAsVariable false in
theorem price_channels (outside : MeasurableOn (fun k => ¬LocalKey k) s)
    (price : w.ChannelPriced s f cap b d z n choose again fs accept) :
    (∑ i ∈ w.successful b d z n choose s accept, f i) ≤
      cap * (w.successful b d z n choose s accept).card := by
  apply w.class_bound b d z n choose again fs s accept
  intro T ht out ha g
  have hn : (w.historyEvent b T d g again fs ∩ s).Nonempty := by
    refine ⟨T,?_⟩
    rw [mem_inter]
    exact ⟨w.self_member b T d g again fs,ht⟩
  apply w.channel_bound (w.menus b T d g) (w.summary b T d g again fs) s f cap
    outside (fun _ _ => rfl) hn _ (price T ht out ha g)
  exact fun x hx => w.conditional_count b T d g again fs s ⟨T,ht⟩ outside (x:=x) hx

#print axioms price_channels
end
end Uniform2754.Menu.Transport.QueueSite.Layout
