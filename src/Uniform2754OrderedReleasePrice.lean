import Uniform2754OrderedShiftFuture
import Uniform2754OrderedFreeSuffix
import Uniform2754OrderedCheckFuture
import Uniform2754OrderedConditionalPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers

section
variable {H : Fin n → Bool} {P : Fin n → Contacts.Path} {l : Rows (Fin n)}
    {ranks : DrawRanks n} {pick : Fin 4 → Fin n}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing
variable {A : Fin n → Contacts.Path} {W : Contacts.Path} {i j : ℕ}

variable {origin : Site} {a a' w' : Contacts.Path}

variable {X : Type} {D : Finset X} {p : X → Contacts.Path}
    {u : ℕ} {V : Finset Seed}

/-- Agreement is required only for pairs with the same directions after release. -/
structure Release (origin : Site) (B s u : ℕ) (p : X → Contacts.Path)
    (D : Finset X) (V : Finset Seed) : Prop where
  native : Sparse p blank D u D.card
  physical : Sparse play blank V u V.card
  align : ∀ x∈D,∀ y∈V,suffixBits p u x=suffixBits play u y →
    Aligned origin B s (p x) (play y)

def physicalAverage (s : ℕ) (w : Contacts.Path)
    (P : Fin n → X → Contacts.Path) (D : Fin n → Finset X) :=
  (∑ x∈Fintype.piFinset D,avg (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future s w (fun k => P k (x k)))) /
    (Fintype.piFinset D).card

theorem releasedPrice {P : Fin n → X → Contacts.Path} {D : Fin n → Finset X}
    {r : Fin n → ℕ} (lo : B ≤ s) (hi : s ≤ 44) (target : Aligned origin B s w W)
    (release : ∀ k,Release origin B s (r k) (P k) (D k) (S k))
    (source : (Fintype.piFinset D).Nonempty) (dest : (Fintype.piFinset S).Nonempty) :
    physicalAverage s w P D ≤ seedAverage s W S := by
  refine byFibers (M:=∏ k,(2:ℚ)^(44-r k)) (prod_pos fun _ _ => by positivity)
    (tails P r) (tails (fun _ => play) r) _ _ source dest
    (tailsCount (fun i => (release i).native)) (tailsCount (fun i => (release i).physical)) ?_
  intro x hx y hy eq
  have same (k : Fin n) := (release k).align (x k) (Fintype.mem_piFinset.mp hx k)
    (y k) (Fintype.mem_piFinset.mp hy k) (congrFun eq k)
  exact le_of_eq (congrArg avg (alignedFuture (P:=fun k => P k (x k)) (A:=play ∘ y) lo hi same target).symm)
#print axioms releasedPrice
end

section
variable {H : Fin n → Bool} {P : Fin n → Contacts.Path} {l : Rows (Fin n)}
    {ranks : DrawRanks n} {pick : Fin 4 → Fin n}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing
variable {A : Fin n → Contacts.Path} {W : Contacts.Path} {i j : ℕ}

variable {origin : Site} {a a' w' : Contacts.Path}

variable {X : Type} {D : Finset X} {p : X → Contacts.Path}
    {u : ℕ} {V : Finset Seed}

theorem Aligned.later (lo : B ≤ s) (start : s ≤ i) (hi : i ≤ 44)
    (eq : Aligned origin B s a a') : Aligned origin B i a a' :=
  ⟨eq.advance lo start hi, fun k l h => eq.bits k (start.trans l) h⟩

theorem releaseFrozen {site : Site} {bits : ℕ → Bool}
    (lo : B ≤ i) (beginAt : i ≤ s) (early : s ≤ 44) (hi : i+j ≤ 44)
    (sp : Sparse p blank D (i+j) D.card)
    (atStart : ∀ x∈D, AnyCut.normal origin B i ((p x).site i) = site)
    (known : ∀ x∈D,∀ b<j,(p x).dir (i+b) = bits b) :
    Release origin B s (i+j) p D (frozen site i j bits) := by
  refine ⟨sp,frozenSparse hi,?_⟩
  intro x hx y hy same
  apply Aligned.later lo beginAt early
  refine ⟨(frozenStart hy).trans (atStart x hx).symm,?_⟩
  intro q l h
  by_cases short : q < i+j
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le l
    exact (frozenBits (by omega) hy b (by omega)).trans (known x hx b (by omega)).symm
  have e := congrFun same ⟨q-(i+j),by omega⟩
  simpa only [suffixBits,Nat.add_sub_of_le (le_of_not_gt short)] using e.symm

def tapeOf (w : Contacts.Path) : Tape := fun k => w.dir (45-k.val)

theorem targetOrigin (w : Contacts.Path) (lo : B ≤ s) (hi : s ≤ 44) :
    Aligned (w.site B) B s w (goal B (tapeOf w)) := by
  apply Aligned.later le_rfl lo hi
  constructor
  · unfold goal
    rw [Coins.right,AnyCut.normal,Nat.sub_self]
    simp [Geometry.size]
  intro i _ h
  change w.dir (45-(45-i))=_
  rw [show 45-(45-i)=i by omega]
#print axioms releaseFrozen
#print axioms targetOrigin
end

section
variable {H : Fin n → Bool} {P : Fin n → Contacts.Path} {l : Rows (Fin n)}
    {ranks : DrawRanks n} {pick : Fin 4 → Fin n}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing
variable {A : Fin n → Contacts.Path} {W : Contacts.Path} {i j : ℕ}

variable {I J X : Type}

open _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem indexSum (e : I ≃ J) (D : I → Finset X) (F : (J → X) → ℚ) :
    (∑ x ∈ Fintype.piFinset D,F (indexValues e X x)) =
      ∑ y ∈ Fintype.piFinset (D ∘ e.symm),F y := by
  apply sum_equiv (indexValues e X)
  · intro x
    rw [Fintype.mem_piFinset,Fintype.mem_piFinset]
    constructor
    · exact fun h j => h (e.symm j)
    intro h i
    simpa only [indexValues,Function.comp_apply,Equiv.coe_fn_mk,Equiv.symm_apply_apply] using h (e i)
  exact fun _ _ => rfl

theorem indexPrice (e : I ≃ Fin n) (D : I → Finset X) (P : I → X → Contacts.Path) :
    _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.mean D (fun x => avg (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future s w (fun i => P i (x i)))) ≤
      physicalAverage s w (P ∘ e.symm) (D ∘ e.symm) := by
  have sizeEq := indexSum e D (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at sizeEq
  unfold _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.mean physicalAverage
  rw [sizeEq,←indexSum e D (fun x => avg (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future s w (fun k => (P ∘ e.symm) k (x k))))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  have p : ((fun j => (P ∘ e.symm) j ((indexValues e X x) j)) ∘ e) =
      (fun i => P i (x i)) := by
    funext i
    simp [indexValues]
  rw [←p]
  exact indexFuture e _ _ _
#print axioms indexPrice
end

end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
