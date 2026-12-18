import Alias29PinWideTicket
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}


variable {a : H → Path} {s q z J : ℕ} {d : Fin 4}
def depth (s : ℕ) (d : Fin 4) (n : ℕ) :=
  if s+d.val+1 ≤ 34 then 8 else
  min 7 (8-d.val + (if n ≤ 10 then 1 else 0) + (if n ≤ 5 then 1 else 0))
def demand (q z s : ℕ) (d : Fin 4) (J : ℕ) :=
  if s+d.val+1 ≤ 34 then Wave.longGoal q z (s+d.val+1) J
  else Wave.threshold q z (s+d.val+1) J
def invoice (q z s : ℕ) (d : Fin 4) (n : ℕ) :=
  let J := depth s d n
  demand q z s d J - n*(2^(d.val+1)-2^(9-J))
theorem need (hs : s+4 ≤ 36) (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)))
    (free : ¬covered w a R (s+d.val)) (J : ℕ) :
    demand q z s d J ≤ ∑ k,scoreAt a w s d J k := by
  rw [show 45-(s+d.val)=46-(s+d.val+1) by omega] at e
  have g : ¬Visited (paths a) (s+d.val+1) (Sibling w (s+d.val)) := fun h => free (Or.inl h)
  unfold demand
  split
  · exact Wave.longBound (f:=frame w (s+d.val)) e g (by omega) hq v J
  exact Wave.excess (f:=frame w (s+d.val)) (h:=10) (w:=512) e g
    (by omega) (by omega) (by decide) (by decide) hq v (2^(9-J))
def Ticket.credit (t : Ticket) (J : ℕ) := t.n+2-2^(9-J)
theorem selectOne {k : H} (h : J ≤ 8) (l : 0 < scoreAt a w s d J k) :
    ∃ t : Ticket,t.d=d ∧ t.j ≤ J ∧ (options 8 t.j t.n).Nonempty ∧
      t.credit J=scoreAt a w s d J k ∧ t.keeps s (a k) w := by
  unfold scoreAt at *
  obtain ⟨j,u,x,m,_,e,b⟩ := Wave.chosen l
  let t : Ticket := ⟨d,j,Wave.amount 512 10 j x-2,by omega⟩
  have hx : x ∈ options 8 t.j t.n := mem_filter.mpr ⟨mem_Icc.mpr ⟨m.1,b⟩,rfl⟩
  refine ⟨t,rfl,u,⟨x,hx⟩,?_,x,hx,locate m.2.2⟩
  have lo : 2 ≤ (2:ℕ)^(9-J) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 9-J)
  simp only [Ticket.credit,t]
  omega
#print axioms need
#print axioms selectOne

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
