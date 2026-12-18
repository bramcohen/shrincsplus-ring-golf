import Gap
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

attribute [local irreducible] edge Joint.read wire lowPos lastBit

inductive Pulse where
  | none | stay | leave | enter | visit | send
  deriving DecidableEq

def pulse (a t : Token) :=
  if a.1=t.1 then if a.2=t.2 then Pulse.stay else Pulse.leave
  else if enter a t then Pulse.enter
  else if visitAlt a t then Pulse.visit
  else if sendAlt a t then Pulse.send
  else Pulse.none

theorem silent {a t : Token} : pulse a t = Pulse.none ↔ ¬touch a t := by
  unfold pulse touch enter visitAlt sendAlt
  split_ifs <;> simp_all

theorem coordinates {a t : Token} :
    (pulse a t = Pulse.stay → a.1=t.1 ∧ a.2=t.2) ∧
    (pulse a t = Pulse.leave → a.1=t.1 ∧ a.2≠t.2) ∧
    (pulse a t = Pulse.enter → a.2.val=1-t.2.val ∧ rel a t=1024+t.2.val) ∧
    (pulse a t = Pulse.visit → a.2.val=t.2.val ∧ rel a t=1025-(t.2.val:ℤ)) ∧
    (pulse a t = Pulse.send → a.2.val=1-t.2.val ∧ rel a t=1025-(t.2.val:ℤ)) := by
  unfold pulse
  by_cases u : a.1=t.1
  · rw [if_pos u]
    split <;> simp_all
  rw [if_neg u]
  have e := inverted a t u
  split
  · rename_i h
    simp [(e.1 h).1,(e.1 h).2.1]
  · split
    · rename_i h
      exact ⟨by simp,by simp,by simp,fun _ => ⟨(e.2.1 h).1,(e.2.1 h).2.1⟩,by simp⟩
    · split
      · rename_i h
        exact ⟨by simp,by simp,by simp,by simp,fun _ => ⟨(e.2.2 h).1,(e.2.2 h).2.1⟩⟩
      · simp

theorem recoverPulse (a b t : Token) (h : pulse a t=pulse b t) (c : touch a t) : a=b := by
  have ca := coordinates (a:=a) (t:=t)
  have cb := coordinates (a:=b) (t:=t)
  cases e : pulse b t with
  | none => exact ((silent.mp (h.trans e)) c).elim
  | stay =>
    have u:=ca.1 (h.trans e)
    have v:=cb.1 e
    exact Prod.ext (u.1.trans v.1.symm) (u.2.trans v.2.symm)
  | leave =>
    have u:=ca.2.1 (h.trans e)
    have v:=cb.2.1 e
    exact Prod.ext (u.1.trans v.1.symm) (Fin.ext (by omega))
  | enter =>
    have u:=ca.2.2.1 (h.trans e)
    have v:=cb.2.2.1 e
    exact noDuplicate a b t (u.2.trans v.2.symm) (u.1.trans v.1.symm)
  | visit =>
    have u:=ca.2.2.2.1 (h.trans e)
    have v:=cb.2.2.2.1 e
    exact noDuplicate a b t (u.2.trans v.2.symm) (u.1.trans v.1.symm)
  | send =>
    have u:=ca.2.2.2.2 (h.trans e)
    have v:=cb.2.2.2.2 e
    exact noDuplicate a b t (u.2.trans v.2.symm) (u.1.trans v.1.symm)

def fires (v x : Path) (n : ℕ) :=
  (edge v n).1≠(edge x n).1 ∧ touch (edge v n) (edge x n)

theorem nextMatch (v x : Path) (n : ℕ) (h : n+1≤44)
    (same : child (edge v n) = child (edge x n)) :
    (edge v (n+1)).1=(edge x (n+1)).1 := by
  rw [edgeChild _ _ h,edgeChild _ _ h] at same
  rw [edge,edge]
  exact Fin.ext same

theorem oneTrigger (v x : Path) (n j : ℕ) (h : n+1+j≤44) (h8 : j≤8)
    (c : touch (edge v n) (edge x n)) :
    ¬ fires v x (n+1+j) := by
  induction j generalizing n with
  | zero =>
    intro u
    exact (afterDeparture v x n 0 h h8 c (fun e => u.1 (nextMatch v x n h e))) u.2
  | succ j ih =>
    by_cases e : child (edge v n) = child (edge x n)
    · rw [show n+1+(j+1)=n+1+1+j by omega]
      exact ih (n+1) (by omega) (by omega) (.inl (nextMatch v x n (by omega) e))
    · exact fun u => afterDeparture v x n (j+1) h h8 c e u.2
#print axioms recoverPulse
#print axioms oneTrigger
end
end Short2755.Primary.Trio.Track
