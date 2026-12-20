import Uniform2754IncompletePrefixCover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

structure PrefixRows (A : Row (j.val+1)) (k : Fin 3) (q L : ℕ) : Prop where
  explicit : A.explicitForest L = true → ∀ c, 2 ≤ c → c ≤ q →
    ∃ F : Fin (A.forest L c).length → Bucket q × Ticket → Prop,
      (∀ z, bySize j k L c z → ∃ i, F i z) ∧
      ∀ i, PrefixCover A k ((A.forest L c).get i)
        (2 * ((A.primary L c).mass A.moment q c : ℚ)) (F i)
  area : A.explicitForest L = false →
    PrefixCover A k (A.tilt L) (2 * ((premium A.moment q 0 (A.tiltPrice L) * A.area L : ℚ≥0) : ℚ))
      (fun z : Bucket q × Ticket => ∃ w, runAt j k L w z)

theorem PrefixRows.cover {A : Row (j.val+1)} (h : PrefixRows (j:=j) A k q L)
    (checks : SuffixChecks A q) (hj : inRange j) (lo : 4 ≤ q) (hi : q ≤ 28) :
    RunCover (j:=j) A k q L := by
  unfold inRange at hj
  constructor
  · intro e c small le
    obtain ⟨F,cov,bills⟩ := h.explicit e c small le
    exact ⟨F,cov,fun i => (bills i).covered checks lo hi (by omega) (by omega)⟩
  intro e
  exact (h.area e).covered checks lo hi (by omega) (by omega)

theorem paidOfPrefixes {D : GapData}
    (data : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      SuffixChecks (D j k i) (i.val+1))
    (rows : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      ∀ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
        PrefixRows (j:=j) (D j k i) k (i.val+1) (s+1)) : Paid D := by
  apply paidOfCovers
  intro j hj k i lo s hs
  exact (rows j hj k i lo s hs).cover (data j hj k i lo) hj lo (by omega)

#print axioms paidOfPrefixes
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
