import Uniform2754OrdinaryHistoryCalendar
import Uniform2754OrdinaryHistoryJointPoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def dominates (v w : Column) := decide (v.1 ≤ w.1 ∧ v.2.1 ≤ w.2.1 ∧ v.2.2 ≤ w.2.2)
def accepts (v : Column) (L : List Column) := L.any (dominates v)

theorem menuChecks : ∀ a c : Fin 2,1 ≤ a.val+c.val →
    (accepts (4*2^a.val,0,0) (choices a.val c.val 9) = true ∧
    accepts (terminal c.val) (choices a.val c.val 12) = true ∧
    accepts (1,1,1) (choices a.val c.val 13) = true ∧
    ∀ i j : Fin 5,i.val ≤ j.val →
      (choices a.val c.val (j.val+9)).all
        (fun v => accepts v (choices a.val c.val (i.val+9))) = true) := by decide +kernel

theorem extend {v w : Column} {L : List Column} (h : below v w) (e : accepts w L = true) :
    under v L := by
  obtain ⟨x,hx,p⟩ := List.any_eq_true.mp e
  have q := of_decide_eq_true p
  exact ⟨x,hx,h.1.trans q.1,h.2.1.trans q.2.1,h.2.2.trans q.2.2⟩

def clip (d : ℕ) := max 9 (min 13 d)

theorem earlier {a c i j : ℕ} {v : Column} (h : valid a c) (t : i ≤ j)
    (e : under v (choices a c (clip j))) : under v (choices a c (clip i)) := by
  obtain ⟨w,hw,p⟩ := e
  have s := (menuChecks ⟨a,by have := h.1;omega⟩ ⟨c,by have := h.2.1;omega⟩ h.2.2).2.2.2
    ⟨clip i-9,by unfold clip;omega⟩ ⟨clip j-9,by unfold clip;omega⟩
    (by dsimp;unfold clip;omega)
  simp only [show clip i-9+9=clip i by unfold clip;omega,
    show clip j-9+9=clip j by unfold clip;omega] at s
  exact extend p (List.all_eq_true.mp s _ hw)

def legal (d bit y : ℕ) :=
  2 ≤ d ∧ bit ≤ 1 ∧ y < 2049 ∧ (d ≤ 9 → bit=0 ∧ window d y)

theorem menuPoint {a c d bit y age : ℕ} (h : valid a c) (lo : age ≤ d) (l : legal d bit y) :
    under (profile a c d bit y) (choices a c (clip age)) := by
  have p := menuChecks ⟨a,by have := h.1;omega⟩ ⟨c,by have := h.2.1;omega⟩ h.2.2
  apply earlier h lo
  by_cases q : d ≤ 9
  · rw [show clip d = 9 by unfold clip;omega]
    obtain ⟨rfl,v⟩ := l.2.2.2 q
    apply extend _ p.1
    have k := calendar h l.1 q v
    split at k
    · exact k
    unfold below at k ⊢
    exact ⟨k.1.trans (Nat.zero_le _),k.2.1,k.2.2⟩
  by_cases r : d ≤ 11
  · rw [show clip d = d by unfold clip;omega]
    exact jointEarly h (by omega) l.2.1 l.2.2.1
  by_cases s : d=12
  · rw [show clip d = 12 by unfold clip;omega]
    exact extend (late h s.ge _ _) p.2.1
  rw [show clip d = 13 by unfold clip;omega]
  exact extend (mature h (by omega) _ _) p.2.2.1

#print axioms menuPoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
