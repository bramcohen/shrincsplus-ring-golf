import Uniform2754OrdinaryHistoryProbeExact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

variable (j : ℕ) (b : Bool)
def rootTest (i : Fin 44) (u : Bool) :=
  if i.val < j then Probe.early i.val u else
    .later i.val (u::List.replicate (44-i.val) false)

theorem rootRequired (i : Fin 44) (u : Bool) : rootTest j i u ∈ probes j b := by
  apply (allProbes _ _ _).mpr
  left
  unfold rootTest
  split
  · exact show i.val < j by assumption
  exact ⟨by omega,i.isLt,by rw [List.length_cons,List.length_replicate];omega⟩

theorem probeCount : 92 ≤ (probes j b).card := by
  let q : (Fin 44 × Bool) ⊕ Fin 4 → Probe :=
    Sum.elim (fun x => rootTest j x.1 x.2) Probe.last
  have inj : Function.Injective q := by
    rintro (⟨i,u⟩|i) (⟨h,v⟩|h) e <;>
      simp only [q,Sum.elim_inl,Sum.elim_inr,rootTest] at e <;>
      (try split_ifs at e) <;> simp_all [Fin.ext_iff]
  have g : univ.image q ⊆ probes j b := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    cases x with
    | inl a => exact rootRequired j b a.1 a.2
    | inr i => exact (allProbes _ _ _).mpr (Or.inl trivial)
  have e := card_le_card g
  rw [card_image_of_injective _ inj,card_univ] at e
  simpa using e

theorem branchCount (hj : j<44) : 2^(45-j) ≤ (probes j b).card := by
  have h : branches j ⊆ probes j b := by
    intro z hz
    obtain ⟨p,_,rfl⟩ := mem_image.mp hz
    exact (allProbes _ _ _).mpr (Or.inl ⟨le_rfl,hj,List.length_ofFn⟩)
  have m := card_le_card h
  unfold branches at m
  rw [card_image_of_injective,card_univ,bitCount] at m
  · exact m
  intro x y e
  exact List.ofFn_injective (Probe.later.inj e).2

theorem interiorCount (hj : j ≤ 27) : 262144 ≤ (probes j b).card :=
  (show 262144 = 2^18 by decide).le.trans
    ((Nat.pow_le_pow_right (by decide) (by omega : 18 ≤ 45-j)).trans (branchCount j b (by omega)))

#print axioms interiorCount
#print axioms probeCount
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
