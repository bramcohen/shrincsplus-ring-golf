import Uniform2754IncompleteTerminalRestrict
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteEndFold (guardSeed billOf)
open _root_.Uniform2754.IncompleteRows (Roots)
variable {T F U S s : Finset (Fin n)} {R : Roots} {a r B : ℕ}

theorem avgOver {A X : Type} [Fintype A] (I : Finset X) (f : A → X → ℚ) :
    avg (fun z => ∑ x ∈ I, f z x) = ∑ x ∈ I, avg (fun z => f z x) := by
  rw [avg,sum_comm,sum_div]
  rfl

def drawGroup (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool)
    (T F U : Finset (Fin n)) (z : EndRow s) : ℚ :=
  if sub : T ∪ F ⊆ s then
    ∑ e ∈ group (T ∪ F) (isCenter T F),
      ((∏ i ∈ T ∪ F, atGuard p B bs U T e i) / 4) *
      Masks.ind (allBranches (T ∪ F) e (pullGuard sub z))
  else 0

theorem drawGroupAvg (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool)
    (U : Finset (Fin n)) (sub : T ∪ F ⊆ s) :
    avg (fun z : EndRow s => drawGroup p B bs T F U z) = guardGroup p B bs T F U := by
  simp only [drawGroup,dif_pos sub]
  rw [avgOver,guardGroup]
  apply sum_congr rfl
  intro e _
  rw [avgTimes,meanPull sub (fun z => Masks.ind (allBranches (T ∪ F) e z)),probability]
  ring

def drawTotal (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool)
    (S F U : Finset (Fin n)) (z : EndRow s) :=
  ∑ d ∈ range (min S.card (4-F.card)+1), ∑ T ∈ S.powersetCard d, drawGroup p B bs T F U z

theorem drawBound (ok : Rates R) (ha : a ≤ 8) (lo : 36 ≤ B)
    (hr : U.Nonempty → 2 ≤ r ∧ r ≤ 28) (bs : List Bool)
    (sep : Disjoint S F) (sub : U ⊆ F) (small : F.card ≤ 4) (inc : S ∪ F ⊆ s) :
    avg (fun z : EndRow s => drawTotal (rates R a r 0) B bs S F U z) ≤
      U.card.factorial * ((F.card-U.card).factorial : ℚ) *
        (guardSeed (billOf _root_.Uniform2754.IncompleteRows.fee) (rates R a r 0 (44-B))
          ⟨S.card,F.card,U.card⟩ : ℚ) := by
  refine le_trans (le_of_eq ?_) (guardBound ok ha lo hr bs sep sub small)
  unfold drawTotal guardTotal
  rw [avgOver]
  apply sum_congr rfl
  intro d _
  rw [avgOver]
  apply sum_congr rfl
  intro T ht
  exact drawGroupAvg _ _ _ _ ((union_subset_union (mem_powersetCard.mp ht).1
    (Subset.refl F)).trans inc)

#print axioms drawBound
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
