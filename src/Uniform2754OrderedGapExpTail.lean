import Uniform2754OrderedGapExpGrowth
import Uniform2754OrderedGapExpRowEq
import Uniform2754OrderedGapDotRows
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


open _root_.Uniform2754.Small.Packed.Columns.Directed

variable {α : Type} (S : Finset α) (v : α → ℕ) (W : α → Paired.Window) (cut : α → ℕ)

def tailRates (n u a : ℕ) (j : α) :=
  Replay.weights (growthNum n u a (W j)) (128*den u a)

def delayed (n u a : ℕ) :=
  ∑ j ∈ S, v j * (2^(256*recentCount (W j)) *
    Replay.pack 256 (omitted cut (tailRates W n u a) j) (n-(W j).k-(W j).x+1))

theorem delayed_bound (hu : Width u) (ha : a < 11) (hn : n ≤ 73)
    (card : S.card ≤ 2^18) (size : ∀ j ∈ S, v j ≤ 2^104)
    (lim : ∀ j ∈ S, recentCount (W j) ≤ n) (D : ℕ → ℚ) (pos : ∀ r, 0 ≤ D r) :
    (∑ j ∈ S, state (v j) * remainder n u a (W j) (cut j) D) ≤
    (∑ d ∈ range (2*n+1), (Oriented.digit (delayed S v W cut n u a) 256 d:ℚ) *
      D (min n d)) / 2^226 := by
  have h : 0 < 128 * den u a := Nat.mul_pos (by decide) (validUnit hu ha).1
  refine le_trans (remainder_price S v W cut n u a
    (T:=tailRates W n u a) (A:=fun j => growthNum n u a (W j)) (B:=fun _ => 128*den u a)
    (fun _ _ => weights_ok _ _ _ h)
    (fun j _ => by rw [growth_fraction hu ha]; exact ⟨by positivity, le_rfl⟩) D pos lim) ?_
  have eq : delayed S v W cut n u a =
      tailWord S v (fun j => recentCount (W j)) (fun j => n-(W j).k-(W j).x+1)
        (omitted cut (tailRates W n u a)) := by
    simp only [delayed,Replay.pack_eq,pow_mul,tailWord,_root_.Uniform2754.Small.Packed.Columns.base]
  have cap (j) (hj : j ∈ S) (r : ℕ) (_ : r < n-(W j).k-(W j).x+1) :
      omitted cut (tailRates W n u a) j r ≤ 2^126 := by
    unfold omitted
    split
    · exact Nat.zero_le _
    exact (weights_limit _ _ h (growth_limit hu hn (lim j hj)) r).trans (by decide +kernel)
  have read (d : ℕ) := tail_read S v (fun j => recentCount (W j))
    (fun j => n-(W j).k-(W j).x+1) (omitted cut (tailRates W n u a))
    card size (fun j _ => by omega) cap d
  simp only [eq,Replay.digit_limb,←show _root_.Uniform2754.Small.Packed.Columns.base = 2^256 by rfl,
    read,le_refl]

#print axioms delayed_bound

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
