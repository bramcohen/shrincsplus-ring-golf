import TraceBase
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

-- For a fixed target, a contact by a helper with a different parent
-- has exactly one of three descriptions. The two coordinates are
-- relative parent position and outgoing bit.
def rel (a t : Token) : ℤ := ((a.1.val:ℤ)-t.1.val)%2049
def shift (a t : Token) : ℤ := ((child a:ℤ)-child t)%2049
def side (t : Token) : ℤ := 1-2*(t.2.val:ℤ)
def enter (a t : Token) := child a=child t
def visitAlt (a t : Token) := child a=sibling t
def sendAlt (a t : Token) := sibling a=sibling t

theorem sideRange (t : Token) : side t = 1 ∨ side t = -1 := by
  unfold side
  omega

theorem relPos (a t : Token) (h : a.1 ≠ t.1) :
    1 ≤ rel a t ∧ rel a t ≤ 2048 := by
  have u : a.1.val ≠ t.1.val := fun p => h (Fin.ext p)
  unfold rel
  omega

theorem shiftEq (a t : Token) :
    shift a t = (2*rel a t + a.2.val - t.2.val)%2049 := by
  unfold shift child rel
  omega

theorem invBit (x : ℤ) (c d : Fin 2) (p : 1 ≤ x ∧ x ≤ 2048)
    (e : (2*x+c.val-d.val)%2049=0) :
    c.val=1-d.val ∧ x=1024+d.val := by
  have eq : (2*x+c.val-d.val)/2049=1 := by omega
  omega

theorem collide (a t : Token) (c d : Fin 2)
    (eq : (2*a.1.val+c.val)%2049 = (2*t.1.val+d.val)%2049) :
    (2*rel a t+c.val-d.val)%2049 = 0 := by
  unfold rel
  omega

def opp (b : Fin 2) : Fin 2 := ⟨1-b.val, by omega⟩

theorem inverted (a t : Token) (h : a.1 ≠ t.1) :
    (enter a t → a.2.val = 1-t.2.val ∧ rel a t = 1024+t.2.val ∧ shift a t = 0) ∧
    (visitAlt a t → a.2.val = t.2.val ∧ rel a t = 1025-(t.2.val:ℤ) ∧ shift a t = side t %2049) ∧
    (sendAlt a t → a.2.val = 1-t.2.val ∧ rel a t = 1025-(t.2.val:ℤ) ∧ shift a t = (2*side t)%2049) := by
  have u := relPos a t h
  rw [shiftEq]
  refine ⟨fun he => ?_,fun hv => ?_,fun hs => ?_⟩
  · have c := collide a t a.2 t.2 he
    have v := invBit _ _ _ u c
    exact ⟨v.1,v.2,c⟩
  · have c := collide a t a.2 (opp t.2) hv
    have v := invBit _ _ _ u c
    simp only [opp] at v
    unfold side
    omega
  · have c := collide a t (opp a.2) (opp t.2) hs
    have v := invBit _ _ _ u c
    simp only [opp] at v
    unfold side
    omega

theorem foreign {a t : Token} (h : a.1 ≠ t.1) (c : touch a t) :
    (rel a t=1024 ∨ rel a t=1025) ∧
    (shift a t=0 ∨ shift a t=side t%2049 ∨ shift a t=(2*side t)%2049) := by
  have v:=inverted a t h
  rcases c with e|e|e|e
  · exact (h e).elim
  · obtain ⟨_,p,u⟩ := v.1 e
    exact ⟨by omega,.inl u⟩
  · obtain ⟨_,p,u⟩ := v.2.1 e
    exact ⟨by omega,.inr (.inl u)⟩
  · obtain ⟨_,p,u⟩ := v.2.2 e
    exact ⟨by omega,.inr (.inr u)⟩

theorem noDuplicate (a b t : Token) (e : rel a t = rel b t) (m : a.2.val=b.2.val) :
    a=b := by
  apply Prod.ext _ (Fin.ext m)
  unfold rel at e
  exact Fin.ext (by omega)

theorem shared (a t : Token) (h : a.1=t.1) :
    (a.2=t.2 ∧ child a=child t ∧ sibling a=sibling t) ∨
    (a.2≠t.2 ∧ child a=sibling t ∧ shift a t=side t%2049) := by
  by_cases e : a.2=t.2
  · rw [Prod.ext h e]
    exact .inl ⟨rfl,rfl,rfl⟩
  have m : a.2.val ≠ t.2.val := fun g => e (Fin.ext g)
  refine .inr ⟨e,?_⟩
  rw [shiftEq]
  have d : a.2.val=1-t.2.val := by omega
  have r : rel a t=0 := by unfold rel; rw [h]; norm_num
  refine ⟨?_,?_⟩
  · unfold child sibling; rw [d,h]
  · rw [r]
    unfold side
    omega

#print axioms inverted
#print axioms foreign
#print axioms shared
end
end Short2755.Primary.Trio.Track
