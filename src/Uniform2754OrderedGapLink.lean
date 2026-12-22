import Uniform2754OrderedGapTranspose
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


variable {α : Type} (S : Finset α) (B : α → Team)

theorem receive_rows (T : Finset Paired.Window) (t : Paired.Window → ℕ → ℕ)
    {f : Position Paired.Window Port → Position α Bool}
    (h : Sheet.Fits (landed T t) (teamSheet S B) f) (n : ℕ) (v : ℕ → ℕ) :
    CoveredBy n (fun F D => (∑ q ∈ T, arrival q (t q) F) + reserve n v F D)
      (teamRows S B n v) := by
  intro F D _ _ cap
  unfold teamRows
  dsimp only
  rw [←landed_sum,←team_sum]
  exact add_le_add (Sheet.transfer _ _ h F (fun i w => (cap i w).1)) le_rfl

def seedSheet (n cut : ℕ) (v : ℕ → ℕ) : Sheet ℕ where
  keys := range (n+1)
  count k := if k ≤ cut then v k else 0
  label k := (false,Paired.origin k)

def seedReserve (cut : ℕ) (v : ℕ → ℕ) (k : ℕ) := if k ≤ cut then 0 else v k

theorem seed_split (n cut : ℕ) (v : ℕ → ℕ) (F : Prices) (D : ℕ → ℚ) :
    startingRows n cut v F D =
      (seedSheet n cut v).sumAt F + reserve n (seedReserve cut v) F D := by
  simp only [startingRows,Sheet.sumAt,seedSheet,reserve,seedReserve,←sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : k ≤ cut <;> simp [h,Directed.state]

theorem begin_rows (n u cut : ℕ) (hu : 0 < u) {f : ℕ → Position α Bool}
    (h : Sheet.Fits (seedSheet n cut (Replay.initial u n cut)) (teamSheet S B) f) :
    CoveredBy n (root n u) (teamRows S B n (seedReserve cut (Replay.initial u n cut))) := by
  intro F D dn dm cap
  refine le_trans (initial_cover n u cut hu F D dn dm cap) ?_
  unfold teamRows
  rw [seed_split,←team_sum]
  exact add_le_add (Sheet.transfer _ _ h F (fun i w => (cap i w).1)) le_rfl

#print axioms receive_rows
#print axioms begin_rows

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
