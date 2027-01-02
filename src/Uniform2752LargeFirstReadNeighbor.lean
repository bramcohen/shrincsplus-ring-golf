import Uniform2752LargeFirstReadDepartures
import Uniform2752RetainedPrefixExitCost
import Uniform2752LargeSweepSources
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)

def out (_b : p.Reads k t r S c x I P N) : Visits t c P N → Prop :=
  Sum.elim (fun _ => False) (Sum.elim (p.departs k t r c x) (fun _ => False))

theorem out_pos (a : Visits t c P N) (ha : b.out a) : 0 < (b.loc a).finish := by
  rcases a with z|a|n
  · exact False.elim ha
  · exact Nat.zero_lt_of_lt (p.run_times k t r c x a).2.1
  exact False.elim ha

variable [Fintype P] [Fintype N] (e : ℕ)

include h in
theorem out_limit (i : I) (hi : i ∈ D) (adm : FirstCover.admissible k q e t)
    (s : ℕ) (hs : s ≤ 8) :
    (univ.filter fun a => b.out a ∧ ((b.loc a).finish-1)/4 = s).card ≤
      e + if Event.width k = 16 ∧ s = 0 then 2 else 0 := by
  let z : Fin 11 := ⟨s,by omega⟩
  let W := univ.filter fun a : Runs t c => runBlock t c a = z ∧ p.departs k t r c x a
  let f := fun a : Runs t c => (Sum.inr (.inl a) : Visits t c P N)
  have sub : (univ.filter fun a => b.out a ∧ ((b.loc a).finish-1)/4 = s) ⊆ W.image f := by
    intro a ha
    obtain ⟨out,eq⟩ := (mem_filter.mp ha).2
    rcases a with u|a|n
    · exact False.elim out
    · refine mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,?_,out⟩,rfl⟩
      change ((p.runPoint k t r c x a).finish-1)/4 = s at eq
      obtain ⟨lo,dur,up⟩ := p.run_times k t r c x a
      exact Fin.ext (show (runBlock t c a).val = s by omega)
    exact False.elim out
  have limit : t.exits z - (if k.val = 0 ∧ s = 0 then 2 else 0) ≤ e :=
    (le_sup (f := t.adjust k) (mem_univ (⟨s,by omega⟩ : Fin 9))).trans adm.2.1
  have bound : W.card ≤ t.exits z := p.departure_count k t r S c
    (b.labels i) x (b.naming i) b.fallback (b.tape i) (h.active i hi) z
  have width : k.val = 0 → Event.width k = 16 := by
    intro eq
    simp [Event.width,eq]
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  split_ifs at * <;> omega

end Reads
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)

def target (w : Path) (a : Interval) (g : Bool) : Prop :=
  if g then Donor.distant w a.start a.src else Donor.normalTarget w a.start a.src

theorem active_neighbor (w : Path) (a d : Interval) (g : Bool)
    (close : Rank.adjacent w a.finish a.dst) (dest : target w d g)
    (pos : 0 < a.finish) (lt : a.finish < d.start) (nz : increment a d ≠ 0) :
    Retained.Local.activeExit d.start (a.finish-1) g := by
  have ne : (leg a d).delta ≠ 0 := by
    rw [increment_eq _ _ lt] at nz
    exact left_ne_zero_of_mul nz
  have near : Donor.neighbor w (leg a d) := by
    change ∃ e ≤ 2, (a.dst+1)%2049 = ((w.site a.finish).val+e)%2049
    rcases close with center|right|left
    · exact ⟨1,by decide,by omega⟩
    · exact ⟨2,by decide,by omega⟩
    exact ⟨0,by decide,by omega⟩
  have lag : (if g then 9 else 10) ≤ d.start-a.finish :=
    Donor.neighbor_lag w (leg a d) g near dest ne
  have up : d.start ≤ a.finish + 10 := ((leg a d).support ne).2.1
  unfold Retained.Local.activeExit
  cases g <;> simp only [Bool.false_eq_true,if_true,if_false,true_and,false_and,or_false] at lag ⊢ <;> omega

include h in
theorem out_close (i : I) (hi : i ∈ D) (a : Visits t c P N) (ha : b.out a) :
    Rank.adjacent (Event.path k r) (b.loc a).finish (b.loc a).dst := by
  rcases a with u|a|n
  · exact False.elim ha
  · have close := p.run_close k t r S c (b.labels i) x (b.naming i) b.fallback
      (b.tape i) (h.active i hi) a _ (p.run_times k t r c x a).2.1 le_rfl
    rw [(p.run_witness k t r S c (b.labels i) x (b.naming i) b.fallback
      (b.tape i) (h.active i hi) a).2.1] at close
    exact close
  exact False.elim ha

end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
