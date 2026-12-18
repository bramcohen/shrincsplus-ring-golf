import Uniform2754OrdinaryCreditJoin
import Uniform2754OrdinaryHistoryJoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Ordinary2754.Second Full2754.Positive
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}
  {r : H → Choice} {b : H → Run} {a : H → Path} {m : Paired.Mask} {d : Fin 4}

theorem weightedBoth (e : Test d w a (fun j => j ∈ m)) (hq : Fintype.card H ≤ q)
    (v : Wave.valid q z) (hx : ∀ j,Choice.Matches (a j) w 28 (r j))
    (hy : ∀ j,Models (a j) w 32 (b j)) {x : Row H 8}
    (later : permits a w 32 q z (fun i => i ∈ loss a w 8 x)) (Y : Menu q z b x)
    (rule : ℕ → ℕ → Move) (depth : ℕ) :
    let i := 28+d.val
    let F := laterMass q z d m r b a w
    let G := ∑ k ∈ Y.choices,if kept a w 32 k.1 then k.2 else 0
    (∃ s : H → ℕ, 1 ≤ continued rule s F depth 254 univ (Ordinary2754.Second.need q z (i+1) 512) ∅ * G ∧
      ∀ j, 0 < s j → ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ ∃ x, markAt (a j) w i k x ∧
        x < size k ∧ s j = Wave.amount 512 10 k x - 2) ∨
    (∃ y, markAt (a y) w i 0 0 ∧ ∃ s : H → ℕ,
      1 ≤ continued rule s (fun V => F (insert y V)) depth 254 (univ.erase y)
        (256-Wave.window q z (36-(i+1)) 256-q*2) ∅ * G ∧
      ∀ j, 0 < s j → ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ stripHit (a j) w i k (s j)) := by
  obtain ⟨o,ok,hit⟩ := approve (a:=a) (w:=w) (r:=b) x hy later
  have l := projectKept (a:=a) (w:=w) (s:=32) (o:=o) (fun j t h => (hit j t h).2)
    Y.choices Y.low (Y.cover o ok)
  rcases weightedLater e hq v hx hy rule depth with ⟨s,p,h⟩|⟨y,root,s,p,h⟩
  · exact Or.inl ⟨s,one_le_mul_of_one_le_of_one_le p l,h⟩
  exact Or.inr ⟨y,root,s,one_le_mul_of_one_le_of_one_le p l,h⟩
#print axioms weightedBoth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
