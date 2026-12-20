import Uniform2754CarrierRankMean
import Uniform2754CarrierRelabel

/-! Put each physical body on the same centered and incoming sets
without changing either run word or its rank charge. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
namespace Coins.Account.CarrierFinite
open Colors PhysicalRanks
variable {n : ℕ} {K A B : Finset (Fin n)}

theorem trace_move {R S : Fin n → Run} (e : Equiv.Perm (Fin n))
    (eq : ∀ i, S (e i) = R i) (act : ∀ i, e i ∈ B ↔ i ∈ A)
    (keep : ∀ i ∈ K, e i = i) (part : participants R = K ∪ A)
    (firstK : first R = K) (tr : R ∈ traces (participants R)) :
    participants S = K ∪ B ∧ S ∈ incomingRuns (K ∪ B) K ∧
    (final S).card = (final R).card := by
  have fixed (i) : e i ∈ K ↔ i ∈ K := by
    constructor
    · intro h
      rwa [show e i = i from e.injective (keep _ h)] at h
    · intro h
      rwa [keep i h]
  have pre (i) : e i ∈ K ∪ B ↔ i ∈ participants R := by
    rw [part,mem_union,mem_union,fixed,act]
  have support : participants S = K ∪ B := by
    ext i
    obtain ⟨i,rfl⟩ := e.surjective i
    rw [pre]
    simp [participants,eq]
  refine ⟨support,mem_filter.mpr ⟨?_,?_⟩,?_⟩
  · apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨i,rfl⟩ := e.surjective i
    simp only [eq,pre]
    exact Fintype.mem_piFinset.mp tr i
  · ext i
    obtain ⟨i,rfl⟩ := e.surjective i
    rw [fixed,← firstK]
    simp [first,eq]
  · symm
    exact card_equiv e (fun i => by simp [final,eq])

theorem body_move (Y : Colors.Body n) (j : Fin 11) (tr : Y.run ∈ traces (participants Y.run))
    (part : participants Y.run = K ∪ A) (firstK : first Y.run = K)
    (len : A.card = B.card) (ha : Disjoint K A) (hb : Disjoint K B) :
    ∃ r ∈ incomingRuns (K ∪ B) K,
      (ribbon Y.run K,ribbon Y.run A) = (ribbon r K,ribbon r B) ∧
      Y.ranks (4*j.val) ≤ Visits.runPrice j (K ∪ B) (final Y.run).card Y.mask.toFinset r := by
  obtain ⟨e,sort,act,keep⟩ := _root_.Uniform2754.CarrierRelabel.ordered len ha hb
  let Z := {Y with run := Y.run ∘ e.symm}
  have eq (i) : Z.run (e i) = Y.run i := by simp [Z]
  obtain ⟨support,mem,live⟩ := trace_move e eq act keep part firstK tr
  refine ⟨Z.run,mem,Prod.ext ?_ ?_,?_⟩
  · change ribbon Y.run K = ribbon Z.run K
    apply List.map_congr_left
    intro i hi
    have h := eq i
    rw [keep i (by simpa using hi)] at h
    exact h.symm
  · change ribbon Y.run A = ribbon Z.run B
    rw [ribbon,ribbon,← sort,List.map_map]
    exact List.map_congr_left (fun i _ => (eq i).symm)
  · rw [ranks_perm (B:=Y) (C:=Z) e eq rfl,← live,← support]
    exact bodyPrice Z j

#print axioms body_move
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
