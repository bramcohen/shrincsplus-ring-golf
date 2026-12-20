import Uniform2754CarrierFactor

/-! The two run words and the deficiency mask fix the physical rank coefficient. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

def rowPerm (j : Fin 11) (e : Equiv.Perm (Fin n)) : Equiv.Perm (Paired.Row (Fin n) j) where
  toFun y := (y.1 ∘ e.symm,y.2)
  invFun y := (y.1 ∘ e,y.2)
  left_inv y := by ext <;> simp
  right_inv y := by ext <;> simp

theorem holes_perm {R S : Fin n → Run} (e : Equiv.Perm (Fin n)) (eq : ∀ i, S (e i) = R i)
    (j : Fin 11) (y : Paired.Row (Fin n) j) :
    holesRow j S (rowPerm j e y) = holesRow j R y := by
  unfold holesRow
  apply List.filter_congr
  intro a _
  simp only [participants,mem_filter,mem_univ,true_and,rowPerm,Equiv.coe_fn_mk,Function.comp_apply]
  simp only [decide_eq_decide]
  rw [e.surjective.exists]
  simp only [eq,Equiv.symm_apply_apply]

theorem ranks_perm {B C : Colors.Body n} (e : Equiv.Perm (Fin n)) (eq : ∀ i, C.run (e i) = B.run i)
    (mask : B.mask=C.mask) (d : ℕ) : B.ranks d = C.ranks d := by
  unfold Body.ranks
  congr 1
  · unfold Leg.rankMass
    split
    · rename_i h
      symm
      rw [avgCongr (rowPerm ⟨d/4,h⟩ e).symm]
      simp only [Equiv.symm_symm,Body.demo,Body.build,mask,holes_perm e eq]
    · rfl
  · exact Fintype.prod_equiv e _ _ (fun i => by rw [eq i])

def countRun (R : Fin n → Run) (A : Finset (Fin n)) (r : Run) :=
  (A.filter fun i => R i = r).card

theorem ribbon_count (R : Fin n → Run) (A : Finset (Fin n)) (r : Run) :
    countRun R A r = ((ribbon R A).filter fun x => x = r).length := by
  unfold ribbon countRun
  rw [List.filter_map,List.length_map]
  have nd := (A.sort_nodup (· ≤ ·)).filter ((fun x => decide (x = r)) ∘ R)
  rw [← List.toFinset_card_of_nodup nd]
  congr 1
  ext i
  simp

theorem chart_counts {x : Colors.Chart n} (h : x.real g q f d M z) (r : Run) :
    Fintype.card {i // x.run i = r} =
      if r = .dark then n - ((anon z x).strip.centers.length + (anon z x).strip.fresh.length)
      else (((anon z x).strip.centers.filter fun a => a = r).length +
            ((anon z x).strip.fresh.filter fun a => a = r).length) := by
  have dis : Disjoint (find z .centered) (x.new z) := by
    apply disjoint_left.mpr
    intro i hi hj
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp (mem_inter.mp hj).1).2
    exact Lane.noConfusion (a.symm.trans b)
  rw [Fintype.card_subtype]
  split
  · subst r
    have e : (univ.filter fun i => x.run i = .dark) = univ \ participants x.run := by
      ext i
      simp [participants]
    rw [e,card_sdiff_of_subset (subset_univ _),participants_eq h,card_union_of_disjoint dis]
    simp [anon,ribbon]
  · rename_i ne
    have e : (univ.filter fun i => x.run i = r) =
        (participants x.run).filter fun i => x.run i = r := by
      ext i
      simp [participants]
      grind
    simp only [anon,← ribbon_count]
    rw [e,participants_eq h,filter_union,card_union_of_disjoint
      (dis.mono (filter_subset _ _) (filter_subset _ _))]
    rfl

theorem same_words {x y : Colors.Chart n} {w : Lanes n} (hx : x.real g q f d M z)
    (hy : y.real g q f d M w) (hc : (anon z x).strip.centers = (anon w y).strip.centers)
    (hf : (anon z x).strip.fresh = (anon w y).strip.fresh) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, y.run (e i) = x.run i := by
  have eq (r : Run) : Fintype.card {i // x.run i = r} = Fintype.card {i // y.run i = r} := by
    rw [chart_counts hx,chart_counts hy,hc,hf]
  let E := fun r => Fintype.equivOfCardEq (eq r)
  exact ⟨Equiv.ofFiberEquiv E,Equiv.ofFiberEquiv_map E⟩

theorem rank_eq {w : Lanes n} {t u : Colors.Strip}
    (ht : t ∈ strips g q f d M z p σ) (hu : u ∈ strips g q f d M w p σ)
    (hc : t.centers = u.centers) (hf : t.fresh = u.fresh) (hm : t.mask = u.mask) :
    t.w.rank = u.w.rank := by
  obtain ⟨b,hb,rfl⟩ := mem_strips.mp ht
  obtain ⟨c,hh,rfl⟩ := mem_strips.mp hu
  have x : (chart g d b).real g q f d M z := ⟨b,hb.1,rfl⟩
  have y : (chart g d c).real g q f d M w := ⟨c,hh.1,rfl⟩
  obtain ⟨e,eq⟩ := same_words x y hc hf
  exact ranks_perm (B:=b.Y) (C:=c.Y) e eq hm d

#print axioms rank_eq
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
