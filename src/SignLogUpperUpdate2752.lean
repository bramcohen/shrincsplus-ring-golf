import SignLogUpperBoard2752

/-! See SignLogUpperBoard2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

theorem Board.restate (b : Board l M H n 0) {n' : ℕ}
    (root : H.active ≠ 1 → n' = n) (pend : u = 0 ∨ u = H.active)
    (localStep : OnTrack l M (H.restate t cu) n' u H.active) :
    Board l M (H.restate t cu) n' u := by
  refine ⟨b.clear,?_,?_⟩
  · intro j lo hi
    rw [restate_recs]
    exact b.data j lo hi
  intro j lo hi
  by_cases eq : j = H.active
  · rw [eq]; exact localStep
  have fr := (restate_frame H t cu j).trans (if_neg eq)
  have ne : j ≠ u := by rcases pend with rfl | rfl <;> omega
  apply (b.track j lo hi).move
  · unfold counter
    rw [fr,if_neg ne,if_neg (show j ≠ 0 by omega)]
    split
    · exact root (by omega)
    · rfl
  · rw [fr]
  · rw [fr]
  · exact fun _ => ⟨restate_recs _ _ _ _,restate_recs _ _ _ _⟩

structure Grow (H G : Heap) : Prop where
  two : 2 ≤ H.active
  active : G.active = H.active
  veto : G.veto = H.veto
  st : (G.frame H.active).step = H.top.step
  cu : (G.frame H.active).cur = H.top.cur
  len : (G.frame H.active).recs.length = H.top.recs.length+1
  same : ∀ j, j ≠ H.active → G.frame j = H.frame j

theorem Grow.need (g : Grow H G) (d : Need M H H.active) : Need M G (G.active/2) := by
  rw [g.active]
  intro j up lo
  have := up.le
  rw [g.same j (by omega)]
  exact d j up.of_parent lo

theorem Grow.children (g : Grow H G) (zero : (H.frame (H.active/2)).cur = 0)
    (ne : (H.frame j).cur ≠ 0) :
    (G.frame (H.dr j)).recs = (H.frame (H.dr j)).recs ∧
      (G.frame (H.pa j)).recs = (H.frame (H.pa j)).recs := by
  have diff : H.active / 2 ≠ j := fun e => ne (e ▸ zero)
  rw [g.same (H.dr j) (by intro e; exact diff (by rw [← e,dr_half])),
      g.same (H.pa j) (by intro e; exact diff (by rw [← e,pa_half]))]
  exact ⟨rfl,rfl⟩

theorem Board.grow (b : Board l M H n u) (g : Grow H G)
    (pending : u = H.active ∨ (u = 0 ∧ count l / 2 ≤ H.active))
    (zero : (H.frame (H.active/2)).cur = 0)
    (data : DataAt l M H.active (G.frame H.active).recs) : Board l M G n 0 := by
  refine ⟨g.veto.trans b.clear,?_,?_⟩
  · intro j lo hi
    by_cases eq : j = H.active
    · rw [eq]; exact data
    · rw [g.same j eq]; exact b.data j lo hi
  intro j lo hi
  apply (b.track j lo hi).move
  · have two := g.two
    unfold counter
    by_cases eq : j = H.active
    · subst j
      have ua : u = H.active := by rcases pending with e | e <;> omega
      simp only [g.len,if_neg (show H.active ≠ 1 by omega),if_neg (show H.active ≠ 0 by omega),
        if_pos ua.symm]
      rfl
    · have ne : j ≠ u := by rcases pending with e | e <;> omega
      rw [g.same _ eq,if_neg (show j ≠ 0 by omega),if_neg ne]
  · by_cases eq : j = H.active
    · rw [eq]; exact g.st
    · rw [g.same _ eq]
  · by_cases eq : j = H.active
    · rw [eq]; exact g.cu
    · rw [g.same _ eq]
  · exact g.children zero

#print axioms Board.restate
#print axioms Grow.need
#print axioms Grow.children
#print axioms Board.grow
end Alias29.U2752.LogHeap.Logical.Upper
