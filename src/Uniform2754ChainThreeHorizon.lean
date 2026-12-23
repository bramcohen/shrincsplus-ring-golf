import Uniform2754ChainThreeCounts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}


namespace Project


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins.Account Coins.Account.CarrierEncode Paired


open Coins CarrierEvent CarrierEncode.OwnerCode



variable {d a : ℕ}


open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix





namespace Counts
open Coins.Density
local notation "edge" => _root_.Short2755.Primary.RootGame.Alias29.step


variable {I : Site → Prop} {G : Gate} {x : Seed}

theorem memAllowed :
    x ∈ allowed I G d ↔ I x.1 ∧ ∀ i < d, G i ((play x).site i) ((play x).dir i) := by
  induction d with
  | zero => simp [allowed]
  | succ d ih =>
    rw [allowed,mem_filter,ih]
    constructor
    · rintro ⟨⟨h,r⟩,e⟩
      refine ⟨h,fun i hi => ?_⟩
      by_cases m : i=d
      · exact m.symm ▸ e
      exact r i (by omega)
    exact fun h => ⟨⟨h.1,fun i hi => h.2 i (by omega)⟩,h.2 d (by omega)⟩

theorem samePast (ha : a ≤ 36) (le : a ≤ d) (h : x ∈ allowed I G d) :
    Density.fiber (allowed I G d) (Density.key a x) =
      Density.fiber (allowed I G a) (Density.key a x) := by
  ext y
  simp only [Density.fiber,mem_filter,memAllowed]
  constructor
  · rintro ⟨⟨m,e⟩,q⟩
    exact ⟨⟨m,fun i hi => e i (by omega)⟩,q⟩
  rintro ⟨⟨m,e⟩,q⟩
  refine ⟨⟨m,fun i hi => ?_⟩,q⟩
  by_cases l : i<a
  · exact e i l
  have A := Density.agree ha q
  rw [A.site i (by omega),A.dir i (by omega)]
  exact (memAllowed.mp h).2 i hi

def reachable (I : Site → Prop) (G : Gate) (a d : ℕ) :=
  (allowed I G d).image fun x => (play x).site a

theorem earlyPeak (ha : a ≤ 36) (le : a ≤ d) :
    peak a (allowed I G d) = (reachable I G a d).sup (table I G a) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro z _
    rcases (Density.fiber (allowed I G d) z).eq_empty_or_nonempty with e|⟨x,hx⟩
    · rw [e,card_empty];exact Nat.zero_le _
    obtain ⟨m,rfl⟩ := mem_filter.mp hx
    rw [samePast ha le m,multiplicity I G (by omega : a ≤ 46)]
    exact le_sup (f:=table I G a) (show (play x).site a ∈ reachable I G a d from mem_image_of_mem _ m)
  apply Finset.sup_le
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have q := le_sup (f:=fun z => (Density.fiber (allowed I G d) z).card)
    (mem_univ (Density.key a x))
  rw [samePast ha le hx,multiplicity I G (by omega : a ≤ 46)] at q
  exact q

#print axioms memAllowed
#print axioms samePast
#print axioms earlyPeak


def exceeds (I : Site → Prop) (G : Gate) (a N : ℕ) : Gate :=
  fun i y b => G i y b ∧ (i = a → N < table I G a y)

theorem threshold (ha : a ≤ 36) (le : a < d) (hd : d ≤ 46) (N : ℕ) :
    peak a (allowed I G d) ≤ N ↔ ∑ y, table I (exceeds I G a N) d y = 0 := by
  have empty : allowed I (exceeds I G a N) d = ∅ ↔
      (∑ y, table I (exceeds I G a N) d y) = 0 := by
    rw [←card_eq_zero,cardinal _ _ hd,Nat.mul_eq_zero,or_iff_left (by positivity)]
  rw [←empty,earlyPeak ha le.le]
  constructor
  · intro bound
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨m,h⟩ := memAllowed.mp hx
    have p : x ∈ allowed I G d := memAllowed.mpr ⟨m,fun i hi => (h i hi).1⟩
    have small : table I G a ((play x).site a) ≤ N :=
      (le_sup (f:=table I G a) (mem_image_of_mem (fun u => (play u).site a) p)).trans bound
    exact (not_lt.mpr small) ((h a le).2 rfl)
  intro e
  apply Finset.sup_le
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨m,h⟩ := memAllowed.mp hx
  by_contra! bad
  have p : x ∈ allowed I (exceeds I G a N) d := by
    apply memAllowed.mpr
    exact ⟨m,fun i hi => ⟨h i hi,by rintro rfl; exact bad⟩⟩
  rw [e] at p
  exact notMem_empty _ p

#print axioms threshold

end Counts
end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
