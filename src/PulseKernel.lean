import PulseGrid
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint (offset nextOffset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000


variable (q : ℕ) (seven : Bool)
theorem maskExists (k r : ℕ) (b : k+r≤q) :
    ∃ I M : Finset (Fin q), Disjoint I M ∧ I.card=k ∧ M.card=r := by
  obtain ⟨I,_,m⟩ := exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin q)).card by rw [card_univ,Fintype.card_fin];omega)
  obtain ⟨M,s,p⟩ := exists_subset_card_eq
    (show r ≤ Iᶜ.card by rw [card_compl,Fintype.card_fin,m];omega)
  exact ⟨I,M,disjoint_left.mpr (fun j h a => mem_compl.mp (s a) h),m,p⟩

theorem tablePositive (t : Fin 14) (k r n d : ℕ) (b : k+r≤q) :
    0 ≤ tableRow seven t q k r n d := by
  obtain ⟨I,M,disj,rfl,rfl⟩ := maskExists q k r b
  let x : Phys := Classical.choice (Fintype.card_pos_iff.mp (by rw [Trio.card];norm_num))
  let α := pulseAlphabet x seven t I M
  letI : ∀ j,Fintype (α.A j) := α.finite
  rw [←rowEquality seven t I M disj n d x]
  exact rankPositive t d α.G α.P α.F α.nn n

def pulseKernel : Kernel where
  edge := fun s k r n d => if k+r≤q then tableRow seven (stageAt s) q k r n d else 0
  pos := by
    intro s k r n d
    split
    · exact tablePositive _ _ _ _ _ _ _ (by assumption)
    · exact le_rfl

theorem pulseReady (x : Phys) (h : ordinaryTarget x seven) :
    realized x seven q (pulseKernel q seven) := by
  intro t I M disj early
  refine ⟨pulseAlphabet x seven t I M,planModel x seven t I M h early,?_⟩
  intro n d
  have m : I.card+M.card≤q := by
    rw [←card_union_of_disjoint disj]
    exact (card_le_univ _).trans_eq (Fintype.card_fin q)
  change rowMass t d n (pulseAlphabet x seven t I M) ≤ _
  rw [rowEquality _ _ _ _ disj]
  simp only [pulseKernel,if_pos m,atFin,le_refl]

variable (i : Fin 31) (x : Phys)
theorem pulseStages (h : ordinaryTarget x seven) (l : Lane) (d : Shifts 14) :
    chargesStage i x seven (pulseKernel (load i) seven) l d :=
  stages _ _ _ _ (pulseReady (load i) seven x h) h l d

theorem pulsePays (h : ordinaryTarget x seven) (hi : layer i=0)
    (last : ℕ → Curve) (nn : ∀ n j, 0 ≤ last n j) :
    exactBill i x last ≤ total (load i) seven (pulseKernel (load i) seven) last :=
  realizationPays i x seven _ (pulseReady (load i) seven x h) h hi last nn

#print axioms pulseStages
#print axioms pulsePays
end
end Short2755.Primary.Trio.Track.Block
