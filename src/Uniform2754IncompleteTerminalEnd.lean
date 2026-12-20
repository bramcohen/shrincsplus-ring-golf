import Uniform2754IncompleteTerminalFlags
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
variable {T F U S : Finset (Fin n)} {R : Roots} {a r B : ℕ}

def guardGroup (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool)
    (T F U : Finset (Fin n)) : ℚ :=
  ∑ e ∈ group (T ∪ F) (isCenter T F),
    (∏ i ∈ T ∪ F, atGuard p B bs U T e i) * (probability (allBranches (T ∪ F) e) / 4)

theorem oneGroup (ok : Rates R) (ha : a ≤ 8) (lo : 36 ≤ B)
    (hr : U.Nonempty → 2 ≤ r ∧ r ≤ 28) (bs : List Bool)
    (sep : Disjoint T F) (sub : U ⊆ F) (small : T.card + F.card ≤ 4) :
    guardGroup (rates R a r 0) B bs T F U ≤
      F.card.factorial * (_root_.Uniform2754.IncompleteRows.fee T.card F.card : ℚ) *
        scale (rates R a r 0 (44-B)) F.card U.card := by
  have bound : (T ∪ F).card ≤ 4 := by rwa [card_union_of_disjoint sep]
  rw [←(counts sep).1,←(counts sep).2]
  apply weightedGuard (isCenter T F) bound _ (by unfold scale; positivity)
  intro e he
  rw [(counts sep).2,←rateProduct _ _ sep sub]
  exact guardProduct ok ha lo hr bs T (mem_filter.mp he).1

def guardTotal (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool)
    (S F U : Finset (Fin n)) :=
  ∑ d ∈ range (min S.card (4-F.card)+1), ∑ T ∈ S.powersetCard d, guardGroup p B bs T F U

theorem guardBound (ok : Rates R) (ha : a ≤ 8) (lo : 36 ≤ B)
    (hr : U.Nonempty → 2 ≤ r ∧ r ≤ 28) (bs : List Bool)
    (sep : Disjoint S F) (sub : U ⊆ F) (small : F.card ≤ 4) :
    guardTotal (rates R a r 0) B bs S F U ≤
      U.card.factorial * ((F.card-U.card).factorial : ℚ) *
        (guardSeed (billOf _root_.Uniform2754.IncompleteRows.fee) (rates R a r 0 (44-B))
          ⟨S.card,F.card,U.card⟩ : ℚ) := by
  rw [←seedSum S _ small (card_le_card sub)]
  refine sum_le_sum fun d hd => sum_le_sum fun T ht => ?_
  obtain ⟨inc,card⟩ := mem_powersetCard.mp ht
  have := mem_range.mp hd
  rw [←card]
  exact oneGroup ok ha lo hr bs (sep.mono_left inc) sub (by omega)

#print axioms guardBound
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
