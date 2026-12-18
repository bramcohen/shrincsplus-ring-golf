import Alias29PinWideChoose
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}


variable {a : H → Path} {s q z : ℕ} {d : Fin 4}
instance : Inhabited Ticket := ⟨⟨0,0,1,by decide⟩⟩
def Part (s q z : ℕ) (d : Fin 4) (n : ℕ) (V : Finset H) (t : H → Ticket) :=
  let J := depth s d n
  let k := invoice q z s d n
  k ≤ ∑ j ∈ V,(t j).credit J ∧
  ∀ j ∈ V,(t j).d=d ∧ (t j).j ≤ J ∧ (options 8 (t j).j (t j).n).Nonempty ∧
    (∑ i ∈ V,(t i).credit J) < k+(t j).credit J
theorem selectPart (hs : s+4 ≤ 36) (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)))
    (free : ¬covered w a R (s+d.val))
    (A : Finset H) (paid : ∀ i ∈ A,exposed (a i) w s d) :
    ∃ V t,Disjoint A V ∧ Part s q z d A.card V t ∧
      ∀ i ∈ V,(t i).keeps s (a i) w := by
  let J := depth s d A.card
  have h : J ≤ 8 := by unfold J depth;split <;> omega
  obtain ⟨V,dis,pay⟩ := trimOverlap h paid (need hs hq v e free J)
  let g := fun i => if i ∈ A then 0 else scoreAt a w s d J i
  have eq (i) (hi : i ∈ V) : g i = scoreAt a w s d J i :=
    if_neg (fun ha => disjoint_left.mp dis ha hi)
  have pos (i) (hi : i ∈ V) : 0 < scoreAt a w s d J i := by
    have l : invoice q z s d A.card ≤ ∑ j ∈ V,g j := pay.paid
    have u : (∑ j ∈ V,g j) < invoice q z s d A.card+g i := pay.trim i hi
    rw [eq i hi] at u;omega
  choose! t ht using fun i hi => selectOne h (pos i hi)
  have sm : ∑ j ∈ V,(t j).credit J = ∑ j ∈ V,g j :=
    sum_congr rfl fun j hj => (ht j hj).2.2.2.1.trans (eq j hj).symm
  refine ⟨V,t,dis,⟨le_trans pay.paid sm.ge,?_⟩,fun i hi => (ht i hi).2.2.2.2⟩
  intro i hi
  obtain ⟨a,b,c,l,_⟩ := ht i hi
  refine ⟨a,b,c,?_⟩
  change (∑ j ∈ V,(t j).credit J) < invoice q z s d A.card+(t i).credit J
  rw [sm,l,←eq i hi]
  exact pay.trim i hi
#print axioms selectPart

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
