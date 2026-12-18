import Uniform2754OrdinaryHistoryRemaining
import Uniform2754OrdinaryHistoryEvidenceReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 16500
variable {H I : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}
  {r : H → Choice} {b : H → Run} {a : H → Path} {m : Paired.Mask} {d : Fin 4}
  {x : Row H 8}

def kept (a : H → Path) (w : Path) (s : ℕ) (i : Plan H) :=
  ∀ j t,i j=some t → t.keeps s (a j) w

omit [Fintype H] [DecidableEq H] in
theorem projectKept {s : ℕ} {o : Plan H} (hit : kept a w s o)
    (S : Finset (Plan H × ℚ)) (low : ∀ i ∈ S,0 ≤ i.2)
    (cover : 1 ≤ ∑ i ∈ S,if subplan i.1 o then i.2 else 0) :
    1 ≤ ∑ i ∈ S,if kept a w s i.1 then i.2 else 0 := by
  refine cover.trans (sum_le_sum (fun i hi => ?_))
  split
  · rename_i sub
    rw [if_pos (show kept a w s i.1 from fun j t h => hit j t (sub j t h))]
  split
  · exact low _ hi
  exact le_rfl

/-- The first plan may use shifted marks. Each successful first assignment
    has its own disjoint continuation in word 7 and can reuse owners in word 8. -/
theorem jointCover (e : Test d w a (fun j => j ∈ m)) (hq : Fintype.card H ≤ q)
    (v : Wave.valid q z) (later : permits a w 32 q z (fun i => i ∈ loss a w 8 x))
    (hx : ∀ j,Choice.Matches (a j) w 28 (r j)) (hy : ∀ j,Models (a j) w 32 (b j))
    (S : Finset I) (mass : I → ℚ) (V : I → Finset H) (valid : I → Prop)
    (low : ∀ i ∈ S,0 ≤ mass i)
    (funds : 1 ≤ ∑ i ∈ S,if valid i then mass i else 0)
    (marked : ∀ i ∈ S,valid i → ∀ j ∈ V i,∃ l ≤ 8,∃ y,y < Geometry.size l ∧
      markAt (a j) w (28+d.val) l y)
    (Y : Menu q z b x) :
    1 ≤ ∑ i ∈ S, if valid i then mass i *
      (∑ f ∈ (remaining q z d m r b (V i)).choices,if kept a w 28 f.1 then f.2 else 0) *
      (∑ k ∈ Y.choices,if kept a w 32 k.1 then k.2 else 0) else 0 := by
  obtain ⟨o,ok,hit⟩ := approve (a:=a) (w:=w) (r:=b) x hy later
  have l := projectKept (a:=a) (w:=w) (s:=32) (o:=o) (fun j t h => (hit j t h).2)
    Y.choices Y.low (Y.cover o ok)
  refine funds.trans (sum_le_sum (fun i hi => ?_))
  split
  · rename_i u
    obtain ⟨p,pos,pay⟩ := collect e hq v (V i) (marked i hi u) hx hy
    have early := projectKept (a:=a) (w:=w) (s:=28) (o:=p) pos _
      (remaining q z d m r b (V i)).low pay
    rw [mul_assoc]
    exact le_mul_of_one_le_right (low i hi) (one_le_mul_of_one_le_of_one_le early l)
  exact le_rfl

def satisfied (d : Fin 4) (m : Paired.Mask) (a : H → Path) (w : Path) (q z : ℕ)
    (x : Row H 8) := Test d w a (fun j => j ∈ m) ∧
      permits a w 32 q z (fun i => i ∈ loss a w 8 x)

theorem certAvg (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (d : Fin 4) (m : Paired.Mask) (a : H → Path) :
    verifiedSuffix d w m a ≤ avg (fun x : Row H 8 =>
      Masks.ind (satisfied d m a w q z x) * finalValue w a) := by
  unfold verifiedSuffix
  by_cases h : Test d w a (fun j => j ∈ m)
  · have eq (x : Row H 8) : satisfied d m a w q z x ↔
        permits a w 32 q z (fun i => i ∈ loss a w 8 x) := and_iff_right h
    rw [if_pos h]
    simp_rw [eq,avgRight]
    exact twelve hq v (by decide : (7:Fin 11).val ≤ 7)
  simp [satisfied,h,Masks.ind,avg]

#print axioms jointCover
#print axioms certAvg
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
