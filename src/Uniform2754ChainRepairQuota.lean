import Alias29PinWideList
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

variable {H : Type} [Fintype H] [DecidableEq H] {a : H → Path} {w : Path}
    {R : Ranks H} {s q z : ℕ} {d : Fin 4}
def cut (s : ℕ) (d : Fin 4) := if s+d.val+1 ≤ 34 then 8 else 7
def quota (s q z : ℕ) (d : Fin 4) (n : ℕ) :=
  demand q z s d (cut s d) - n*(2^(d.val+1)-2^(9-cut s d))
def legal (s : ℕ) (d : Fin 4) (t : Ticket) :=
  t.d=d ∧ t.j ≤ cut s d ∧ (options 8 t.j t.n).Nonempty ∧ 0 < t.credit (cut s d)
theorem supply (hs : s+4 ≤ 36) (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)))
    (free : ¬covered w a R (s+d.val))
    (A : Finset H) (paid : ∀ i ∈ A,exposed (a i) w s d) :
    ∃ V, ∃ t : H → Ticket, Disjoint A V ∧ quota s q z d A.card ≤ ∑ i ∈ V,(t i).credit (cut s d) ∧
      ∀ i ∈ V,legal s d (t i) ∧ (t i).keeps s (a i) w := by
  let J := cut s d
  have h : J ≤ 8 := by unfold J cut;split <;> omega
  obtain ⟨V,dis,pay⟩ := trimOverlap h paid (need hs hq v e free J)
  let g := fun i => if i ∈ A then 0 else scoreAt a w s d J i
  have eq (i) (hi : i ∈ V) : g i = scoreAt a w s d J i :=
    if_neg (fun ha => disjoint_left.mp dis ha hi)
  have pos (i) (hi : i ∈ V) : 0 < scoreAt a w s d J i := by
    have l : quota s q z d A.card ≤ ∑ j ∈ V,g j := pay.paid
    have u : (∑ j ∈ V,g j) < quota s q z d A.card+g i := pay.trim i hi
    rw [eq i hi] at u;omega
  choose! t ht using fun i hi => selectOne h (pos i hi)
  have sm : ∑ j ∈ V,(t j).credit J = ∑ j ∈ V,g j :=
    sum_congr rfl fun j hj => (ht j hj).2.2.2.1.trans (eq j hj).symm
  refine ⟨V,t,dis,le_trans pay.paid sm.ge,?_⟩
  intro i hi
  obtain ⟨e₁,b,c,l,m⟩ := ht i hi
  exact ⟨⟨e₁,b,c,l.symm ▸ pos i hi⟩,m⟩
#print axioms supply
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair

