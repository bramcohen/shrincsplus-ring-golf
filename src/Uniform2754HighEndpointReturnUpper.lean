import Uniform2754ChainLateProofPopulation
import Uniform2754HighEndpointReturnHit
/-! Population.upper with returns: the shape probability also pays, for each returning key a
in S, the pin 2^-min(11, (z₂ a).i - (heads ys a).i) of its second marker z₂ a. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

variable {n j h : ℕ} {k : Fin 3} {x : Ticket} (v : Population k n j x)

theorem Population.headsOnly {b : Bucket n} {xs : List (Cover.Mark (Fin n))}
    (hh : h ≤ 11) (last : j+h ≤ 46) (hb : history v.H b) (e : realization k x j h b xs)
    (ys : List (Cover.Mark (Fin n))) (sub : ∀ y ∈ ys, y ∈ xs) :
    probability (fun a => history v.H a ∧
        ∀ c ∈ owners ys, matchesAt k (Event.path k x) j (heads ys c) (a c)) ≤
      probability (history v.H) * sizeFactor xs.length * ∏ a ∈ owners ys, v.unit a := by
  let T := owners ys
  have eq : T = (v.R ∩ T) ∪ (v.U ∩ T) ∪ (v.C ∩ T) := by
    ext a
    have m := v.all a
    simp only [mem_inter,mem_union] at m ⊢
    tauto
  apply descriptionCost (k:=k) (x:=x) (rates:=v.base)
  refine ⟨v.R ∩ T,v.U ∩ T,v.C ∩ T,heads ys,v.r,v.d,v.inner,h,Event.tapes k b,xs,rfl,e,hh,
    eq,v.disjoint.mono inter_subset_left inter_subset_left,
    v.separate.mono inter_subset_left (union_subset_union inter_subset_left inter_subset_left),
    ?_,?_,fun a ha => v.valid a (mem_inter.mp ha).1,
    fun a ha => v.site a (mem_inter.mp ha).1 _ (hb a),
    fun a ha => v.unique a (mem_inter.mp ha).1,?_,
    fun a ha => v.untouched a (mem_inter.mp ha).1,
    fun a ha => v.center a (mem_inter.mp ha).1,?_,?_,?_⟩
  · rw [←eq]
    exact fun a ha => ⟨sub _ (headSpec a ha).1,(headSpec a ha).2.1⟩
  · rw [←eq]
    intro a ha
    have m : (heads ys a).i < h :=
      (Cover.Band.Trail.after _ e _ (sub _ (headSpec a ha).1)).1.1
    omega
  · intro a ha
    have g := (mem_inter.mp ha).1
    exact ⟨(v.valid a g).2.1.trans (Nat.le_add_right _ _),v.stable a g⟩
  · exact fun a ha => ⟨Nat.le_add_right _ _,v.stay a (mem_inter.mp ha).1⟩
  · exact fun b' z => z
  · intro a ha
    simp [datedRate,Population.base,T,ha]

theorem Population.exposedAll (a : Fin n) :
    ∃ r, r ≤ j+1 ∧ Exposed k r (v.H a) := by
  have m := v.all a
  simp only [mem_union] at m
  rcases m with (g|g)|g
  · exact ⟨v.r a,(v.valid a g).2.1,v.stable a g⟩
  · refine ⟨0,Nat.zero_le _,?_⟩
    rw [v.untouched a g]
    intro c _ m y d hy
    unfold Event.owner at *
    simpa only [Wide.owner] using hy
  · exact ⟨j+1,le_refl _,v.stay a g⟩

theorem Population.upperReturn {b : Bucket n} {xs : List (Cover.Mark (Fin n))}
    (hh : h ≤ 11) (last : j+h ≤ 46) (hb : history v.H b) (e : realization k x j h b xs)
    (ys : List (Cover.Mark (Fin n))) (sub : ∀ y ∈ ys, y ∈ xs)
    (S : Finset (Fin n)) (hS : S ⊆ owners ys) (z₂ : Fin n → Cover.Mark (Fin n))
    (m₂ : ∀ a ∈ S, z₂ a ∈ ys ∧ (z₂ a).key = a) (l : ∀ a ∈ S, (heads ys a).i ≤ (z₂ a).i) :
    probability (fun a => history v.H a ∧ shape k (Event.path k x) j ys a) ≤
      probability (history v.H) * sizeFactor xs.length * (∏ a ∈ owners ys, v.unit a) *
        ∏ a ∈ S, (1/2^(min 11 ((z₂ a).i - (heads ys a).i)) : ℚ) := by
  have bnd (a : Fin n) (ha : a ∈ S) : j+1+(z₂ a).i ≤ 46 := by
    have m : (z₂ a).i < h := (Cover.Band.Trail.after _ e _ (sub _ (m₂ a ha).1)).1.1
    omega
  have exp (a : Fin n) (_ : a ∈ S) : ∃ r, r ≤ j+1+(heads ys a).i ∧ Exposed k r (v.H a) := by
    obtain ⟨r,hr,ex⟩ := v.exposedAll a
    exact ⟨r,by omega,ex⟩
  have lift := returnLift k (Event.path k x) v.H (owners ys) S hS (heads ys) z₂ exp l bnd
  refine le_trans (probMono ?_) (lift.trans (mul_le_mul_of_nonneg_right
    (v.headsOnly hh last hb e ys sub) (prod_nonneg fun _ _ => by positivity)))
  intro c q
  refine ⟨⟨q.1,fun a ha => ?_⟩,fun a ha => ?_⟩
  · have m := q.2 _ (headSpec a ha).1
    rw [(headSpec a ha).2.1] at m
    exact m
  · have m := q.2 _ (m₂ a ha).1
    rw [(m₂ a ha).2] at m
    exact m
#print axioms Population.upperReturn
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
