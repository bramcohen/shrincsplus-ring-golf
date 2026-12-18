import Uniform2754OutsideTripleOverlapPostLocal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3900000
set_option maxRecDepth 22000
variable {n t b j : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ}
variable (D : Traffic n)

/-- Old labels requiring a reduced preceding interval. At distance nine,
only coordinate zero can reappear. -/
def oldPins (j t : ℕ) (L : List (Mark n)) : Finset (Fin n) :=
  univ.filter fun i => ∃ m∈L, m.u=j ∧ m.i=i ∧ (t=j+9 → m.y=0)

def postSpan (j t : ℕ) (L : List (Mark n)) (i : Fin n) :=
  if i ∈ oldPins j t L ∧ j+9 ≤ t then min (D.toSchedule.span t i) (t-j-1)
  else D.toSchedule.span t i

theorem postLocal {L : List (Mark n)}
    (supported : D.Supported k r W) (hb : b≤1) (ht : t≤33)
    (prior : j<t) (ne : t≠j+1 ∨ b=1)
    (ok : ∀ m∈L, m.y ≤ 2^m.c ∧ (m.u=j ∧ m.c≤1 ∨ t < m.u ∧ m.u+m.c ≤ 43))
    (i : Fin n) (away : t+1 ∉ D.times i ∧ t+1 ∉ D.starts i) :
    Repair.Local k t r (fun a => W a * cost k r L a) i (0,b)
      (1/((2:ℚ)^(D.postSpan j t L i+b-2)-1)) := by
  obtain ⟨lo,hi⟩ := D.toSchedule.interval t i
  refine D.bridgeLocal supported hb ht ?_ ?_ away ?_
  · unfold postSpan; split <;> omega
  · unfold postSpan; split <;> omega
  intro m hm e x pin at0
  obtain ⟨y,⟨u,c⟩|⟨future,lim⟩⟩ := ok m hm
  · rw [u] at pin ⊢
    rcases postPin prior c hb y pin at0 with near|⟨nine,zero⟩|late
    · omega
    · have olds : i ∈ oldPins j t L := mem_filter.mpr ⟨mem_univ _,m,hm,u,e,fun _ => zero⟩
      rw [postSpan,if_pos ⟨olds,by omega⟩]
      left;omega
    have olds : i ∈ oldPins j t L :=
      mem_filter.mpr ⟨mem_univ _,m,hm,u,e,fun _ => by omega⟩
    rw [postSpan,if_pos ⟨olds,by omega⟩]
    left;omega
  have gap := lt_of_not_ge fun bad => pairWide future bad hb y at0 pin
  omega

#print axioms postLocal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
