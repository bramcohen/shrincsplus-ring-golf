import Uniform2754ChainRimRelease
import Uniform2754ChainRimLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}

open Wide.History2754.Witness.Repeated Bands

variable {g : H → Status} {u : ℕ} {j : H}

open Bands.Cohorts Wide.History2754.Draws

variable {p : H → Run}

theorem onCard {w : ℕ} (mem : p ∈ Wide.available u w g) :
    (univ.filter fun j => p j ≠ .dark).card =
      (Cohorts.live g).card + Bands.activations g p := by
  have eq : (univ.filter fun j => p j ≠ .dark) = Cohorts.live g ∪ entered g p := by
    ext x
    rw [mem_filter,mem_union]
    constructor
    · rintro ⟨_,on⟩
      cases e : (g x).live
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _,e,on⟩)
      exact Or.inl (mem_filter.mpr ⟨mem_univ _,e⟩)
    rintro (live|hit)
    · exact ⟨mem_univ _,activeLive mem live⟩
    exact ⟨mem_univ _,(mem_filter.mp hit).2.2⟩
  have sep : Disjoint (Cohorts.live g) (entered g p) := by
    refine disjoint_left.mpr fun x a z => ?_
    have e := (mem_filter.mp a).2
    rw [(mem_filter.mp z).2.1] at e
    contradiction
  rw [eq,card_union_of_disjoint sep]
  rfl

theorem freshLabels (ok : Well 7 g) (hr : p ∈ Wide.available u 7 g)
    (hb : b ∈ Wide.available u 8 (Cohorts.moved 7 g p))
    (pay : 0 < ∏ x,Wide.fee u 8 (Cohorts.moved 7 g p x) (b x)) :
    Assignment.extra (Choice.plain ∘ p) b = released 7 (Cohorts.moved 7 g p) := by
  ext x
  constructor
  · intro h
    obtain ⟨i,_,w,m,_,e⟩ := newStatus x ok hr hb h
    have dark : b x = .dark := (mem_filter.mp (mem_sdiff.mp h).1).2
    have stat : status g (Choice.plain ∘ p) b x = Cohorts.moved 7 g p x := by
      simp only [status,Wide.plainAfter,dark,Status.after,Choice.shape,if_true]
      rfl
    rw [stat] at e
    exact mem_filter.mpr ⟨mem_univ _,i,w,m,e⟩
  intro h
  obtain ⟨i,w,m,e⟩ := (mem_filter.mp h).2
  have on : p x ≠ .dark := by
    intro k
    rw [movedOff x k] at e
    exact origin ok x (mem_filter.mpr ⟨mem_univ _,i,w,m,e⟩)
  have dark : b x = .dark := by
    by_contra light
    have zero : Wide.fee u 8 (Cohorts.moved 7 g p x) (b x) = 0 := by
      rw [e,Wide.fee,Paired.cost,if_neg (show (Choice.plain (b x)).shape ≠ .dark from light)]
      rw [Assignment.nextDark (by decide : 8-7 ≤ 1)]
      ring
    exact pay.ne' (prod_eq_zero (mem_univ x) zero)
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,dark⟩,?_⟩
  exact fun t => on (Choice.plain.inj (mem_filter.mp t).2.1)

theorem counts (ok : Well 7 g) (hr : p ∈ Wide.available u 7 g)
    (hb : b ∈ Wide.available u 8 (Cohorts.moved 7 g p))
    (pay : 0 < ∏ x,Wide.fee u 8 (Cohorts.moved 7 g p x) (b x)) :
    let g' := Cohorts.moved 7 g p
    (Assignment.extra (Choice.plain ∘ p) b).card =
      (Cohorts.live g).card + Bands.activations g p - (Cohorts.live g').card ∧
    (Assignment.common (Choice.plain ∘ p) b).card =
      Fintype.card H - ((Cohorts.live g).card + Bands.activations g p + Bands.activations g' b) ∧
    live8 b = (Cohorts.live g').card + Bands.activations g' b := by
  have ex := congrArg Finset.card (freshLabels ok hr hb pay)
  rw [latest ok hr] at ex
  have sz : (Cohorts.live (Cohorts.moved 7 g p)).card ≤
      (Cohorts.live g).card + Bands.activations g p := by
    rw [←onCard hr]
    apply card_le_card
    intro x hx
    by_cases h : p x = .dark
    · have a := (mem_filter.mp hx).2
      rw [movedOff x h] at a
      exact (activeLive hr (mem_filter.mpr ⟨mem_univ _,a⟩) h).elim
    exact mem_filter.mpr ⟨mem_univ _,h⟩
  refine ⟨ex,?_,onCard hb⟩
  have total := card_sdiff_add_card_eq_card (commonSub (Choice.plain ∘ p) b)
  change (Assignment.extra _ _).card + _ = _ at total
  have avail : (eligibleLate b).card = Fintype.card H - live8 b := by
    rw [show eligibleLate b = (univ.filter fun i => b i ≠ .dark)ᶜ by ext; simp [eligibleLate],card_compl]
    rfl
  rw [avail,show live8 b = _ from onCard hb] at total
  omega

#print axioms counts
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
