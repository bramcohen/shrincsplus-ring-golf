import Uniform2754OrdinaryHistoryDrawBoth
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Ordinary2754.Second Full2754.Positive
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable (rules : Draws.Rules) (fuel : ℕ)
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}
  {r : H → Choice} {b : H → Run} {a : H → Path} {m : Paired.Mask} {d : Fin 4}


/-- Fix the first selection before averaging the next row. -/
theorem beforeAverage (prior : ∀ i,before (r i) d) (e : Test d w a (fun j => j ∈ m)) (hq : Fintype.card H ≤ q)
    (v : Wave.valid q z) (hx : ∀ j,Choice.Matches (a j) w 28 (r j))
    (hy : ∀ j,Models (a j) w 32 (b j)) (Y : ∀ x : Row H 8,Menu q z b x)
    (rule : ℕ → ℕ → Move) (depth : ℕ) :
    let i := 28+d.val
    let F := laterMass rules fuel q z d m r b a w
    let G := avg fun x : Row H 8 =>
      (∑ k ∈ (Y x).choices,if kept a w 32 k.1 then k.2 else 0) * finalValue w a
    (∃ s : H → ℕ, verifiedSuffix d w m a ≤ continued rule s F depth 254 (openOwners r b) (Ordinary2754.Second.need q z (i+1) 512 - (∑ j,withheld d (r j))) ∅ * G ∧
      ∀ j, 0 < s j → ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ ∃ x, markAt (a j) w i k x ∧
        x < size k ∧ s j = Wave.amount 512 10 k x - 2) ∨
    (∃ y ∈ openOwners r b, markAt (a y) w i 0 0 ∧ ∃ s : H → ℕ,
      verifiedSuffix d w m a ≤ continued rule s (fun V => F (insert y V)) depth 254 ((openOwners r b).erase y)
        (256-Wave.window q z (36-(i+1)) 256-q*2 - (∑ j,withheld d (r j))) ∅ * G ∧
      ∀ j, 0 < s j → ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ stripHit (a j) w i k (s j)) := by
  have link (B : ℚ) (p : 1 ≤ B) :
      verifiedSuffix d w m a ≤ B * avg (fun x : Row H 8 =>
        (∑ k ∈ (Y x).choices,if kept a w 32 k.1 then k.2 else 0) * finalValue w a) := by
    apply (certAvg hq v d m a).trans
    refine le_trans ?_ (le_mul_of_one_le_left ?_ p)
    · apply avgMono
      intro x
      apply mul_le_mul_of_nonneg_right _ (finalNN w a)
      unfold Masks.ind
      split
      · rename_i yes
        obtain ⟨o,ok,hit⟩ := approve (a:=a) (w:=w) (r:=b) x hy yes.2
        exact projectKept (a:=a) (w:=w) (s:=32) (o:=o) (fun j t h => (hit j t h).2)
          (Y x).choices (Y x).low ((Y x).cover o ok)
      apply sum_nonneg
      intro k hk
      split
      · exact (Y x).low _ hk
      exact le_rfl
    unfold avg
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro x _
    apply mul_nonneg _ (finalNN w a)
    apply sum_nonneg
    intro k hk
    split
    · exact (Y x).low _ hk
    exact le_rfl
  rcases weightedLater rules fuel prior e hq v hx hy rule depth with ⟨s,p,h⟩|⟨y,free,root,s,p,h⟩
  · exact Or.inl ⟨s,link _ p,h⟩
  exact Or.inr ⟨y,free,root,s,link _ p,h⟩
#print axioms beforeAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
