import Uniform2752LargeFirstRoute
import Uniform2752MarkedPhysical
import Uniform2752InteriorFoldLaw
import Uniform2752LargeCut

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset Contacts Paths Batch Contacts.Sieve.Large Contacts.Sieve.Small
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
variable {X : Type}

theorem choices_nonneg (w : X → ℕ) (n c : ℕ) (s : Finset X) (pay : List X → ℚ)
    (hp : ∀ xs, 0 ≤ pay xs) : 0 ≤ choices w n c s pay := by
  induction n generalizing c s pay with
  | zero => exact hp []
  | succ n ih =>
    rw [choices]
    exact sum_nonneg fun x _ => mul_nonneg (by positivity) (ih _ _ _ (fun ys => hp (x :: ys)))

theorem sum_cover {I : Type} (D : Finset I) (P : Prop) (b : I → ℚ)
    (pos : ∀ i ∈ D, 0 ≤ b i) (hit : P → ∃ i ∈ D, 1 ≤ b i) :
    (if P then (1:ℚ) else 0) ≤ ∑ i ∈ D, b i := by
  split
  next h =>
    obtain ⟨i,hi,le⟩ := hit h
    exact le.trans (single_le_sum pos hi)
  next => exact sum_nonneg pos

def listsOn {X : Type} (s : Finset X) :=
  s.powerset.biUnion fun t => t.toList.permutations.toFinset

theorem listsOn_mem {X : Type} {s : Finset X} {xs : List X}
    (valid : ∀ x ∈ xs, x ∈ s) (nd : xs.Nodup) : xs ∈ listsOn s := by
  let : DecidableEq X := fun _ _ => Classical.propDecidable _
  have sub : xs.toFinset ⊆ s := fun _ hx => valid _ (List.mem_toFinset.mp hx)
  refine mem_biUnion.mpr ⟨xs.toFinset,mem_powerset.mpr sub,List.mem_toFinset.mpr ?_⟩
  apply List.mem_permutations.mpr
  exact (List.perm_ext_iff_of_nodup nd (nodup_toList _)).mpr (by simp)

-- Keep membership proofs from evaluating every permutation of every subset.
attribute [irreducible] listsOn

def routes := (listsOn arcs).filter Enumerated

theorem route_of_enumerated (xs : List Arc) (hxs : Enumerated xs) : xs ∈ routes := by
  have nd : xs.Nodup := hxs.increasing.imp (fun {x y} h eq => by subst y; exact lt_irrefl _ h.1)
  have listed : xs ∈ listsOn arcs := listsOn_mem hxs.valid nd
  unfold routes
  rw [mem_filter]
  exact And.intro listed hxs

/-- Length and demand are chosen from public interval data before the draw. -/
structure Plan (q : ℕ) where
  len : List Arc → ℕ
  need : List Arc → ℕ
  budget : ∀ xs ∈ routes, need xs ≤
    windowDemand (FirstBooks.C q) xs.toFinset - 4 * eta (gaps xs.toFinset)
  legal : ∀ xs ∈ routes, len xs = 0 ∨ 8*(len xs-1) < need xs

variable {q : ℕ}

def charge (P : Plan q) (k : Fin 3) (j : ℕ) (a : Bucket q) (r : Ticket) : ℚ :=
  ∑ xs ∈ routes, routePrice (firstFrame k r j) (Event.tapes k a) (j+1) xs (P.len xs) (P.need xs)

theorem covers_draw (P : Plan q) (lo : 29 ≤ q) (hi : q ≤ 45)
    (k : Fin 3) (j : ℕ) (hj : j < 36) (a : Bucket q) (r : Ticket) :
    Masks.ind (deepAt j k q a r) ≤ charge P k j a r := by
  unfold charge Masks.ind
  apply sum_cover
  · intro xs _
    unfold routePrice
    apply choices_nonneg
    intro ys
    unfold markerPrice assignments
    split
    · exact sum_nonneg fun _ _ => by split <;> norm_num
    · exact le_rfl
  · intro h
    obtain ⟨xs,hxs,_,pay⟩ := deep_route lo hi hj h
    have mem : xs ∈ routes := route_of_enumerated xs hxs
    exact ⟨xs,mem,pay _ _ (P.budget xs mem) (P.legal xs mem)⟩

def retainedCost (P : Plan q) (k : Fin 3) (j : ℕ) : ℚ :=
  avg fun a : Bucket q => avg fun r : Ticket =>
    if MiddleBand.allowed (MiddleBand.physical k q) a r then charge P k j a r else 0

theorem retained_le (P : Plan q) (lo : 29 ≤ q) (hi : q ≤ 45)
    (k : Fin 3) (j : ℕ) (hj : j < 36) :
    prob q (fun a r => deepAt j k q a r ∧ MiddleBand.allowed (MiddleBand.physical k q) a r)
      ≤ retainedCost P k j := by
  apply InteriorFold.Law.avg_mono
  intro a
  apply InteriorFold.Law.avg_mono
  intro r
  by_cases h : MiddleBand.allowed (MiddleBand.physical k q) a r
  · simpa only [h,and_true,if_true] using covers_draw P lo hi k j hj a r
  · simp only [h,and_false,Masks.ind,if_false,le_refl]

#print axioms retained_le
#print axioms choices_nonneg
#print axioms sum_cover
#print axioms listsOn_mem
#print axioms route_of_enumerated
#print axioms covers_draw

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
