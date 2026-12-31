import Uniform2754HighSourceOrbitSchedule
import Alias29ContactsReturn
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 19000

def apart (a w : Site) (r : ℤ) := closeTo a w r ∧ a≠w
def offset (a w : Site) (d : ℤ) := Geometry.same ((a.val:ℤ)-w.val) d
def outer (a w : Site) := offset a w 1023 ∨ offset a w (-1023)
def leave (a w : Site) := apart a w 2 ∨ outer a w

theorem miss {a w : Site} {r : ℤ} (h : apart a w r) (small : r≤1023) (b c : Bool) :
    step a b≠step w c := by
  obtain ⟨⟨d,l,u,e⟩,ne⟩ := h
  intro hit
  exact aliasSeparated (aliasNeeded ne hit) (Eq.symm e : Geometry.same d ((a.val:ℤ)-w.val))
    (by omega) (by omega)

theorem spread {a w : Site} {r : ℤ} (h : apart a w r) (bound : r≤511) (b c : Bool) :
    apart (step a b) (step w c) (2*r+1) :=
  ⟨nearChild h.1 b c,miss h (by omega) b c⟩

theorem outerApart {a w : Site} (h : outer a w) : apart a w 1023 := by
  refine ⟨?_,?_⟩
  · rcases h with h|h
    · exact ⟨1023,by decide,by decide,h⟩
    exact ⟨-1023,by decide,by decide,h⟩
  rintro rfl
  simp [outer,offset,Geometry.same] at h

theorem away {a w : Site} (h : outer a w) (b c : Bool) :
    apart (step a b) (step w c) 4 := by
  have ap := outerApart h
  unfold outer offset Geometry.same at h
  have h' : Geometry.same ((a.val:ℤ)*2-2*w.val) (-3) ∨
      Geometry.same ((a.val:ℤ)*2-2*w.val) 3 := by unfold Geometry.same;omega
  obtain ⟨s,d,p⟩ : ∃ s : ℤ,(s = -3 ∨ s=3) ∧ Geometry.same ((a.val:ℤ)*2-2*w.val) s :=
    h'.elim (fun e => ⟨-3,Or.inl rfl,e⟩) (fun e => ⟨3,Or.inr rfl,e⟩)
  constructor
  · refine ⟨s+b.toNat-c.toNat,?_,?_,?_⟩
    · cases b <;> cases c <;> simp <;> omega
    · cases b <;> cases c <;> simp <;> omega
    unfold Geometry.same at *
    simp only [step]
    omega
  exact miss ap le_rfl b c

theorem rise {a w : Site} (h : leave a w) (b c : Bool) :
    apart (step a b) (step w c) 5 := by
  rcases h with h|h
  · exact spread h (by decide) b c
  obtain ⟨⟨d,l,u,e⟩,ne⟩ := away h b c
  exact ⟨⟨d,by omega,by omega,e⟩,ne⟩

variable {a w : Path} {r : ℤ} {j : ℕ}
theorem distance (h : apart (a.site j) (w.site j) r) (d : ℕ)
    (small : (r+1)*size d≤1024) :
    apart (a.site (j+d)) (w.site (j+d)) ((r+1)*size d-1) := by
  induction d with
  | zero => simpa [size] using h
  | succ d ih =>
    rw [size_succ,←mul_assoc,mul_comm (r+1) 2,mul_assoc] at small
    rw [←Nat.add_assoc,Path.follows,Path.follows,size_succ,
      show (r+1)*(2*size d)-1=2*((r+1)*size d-1)+1 by ring]
    exact spread (ih (by omega)) (by omega) _ _

theorem noPair {a w : Site} {r : ℤ} (h : apart a w r) (small : r≤1023) (c : Bool) :
    ¬Pair a (step w c) := by
  rintro (f|f)
  · exact miss h small _ _ f.symm
  exact miss h small _ _ f.symm

theorem shortDistance (h : leave (a.site j) (w.site j)) (d : ℕ) (small : d≤7) :
    apart (a.site (j+1+d)) (w.site (j+1+d)) (6*size d-1) := by
  have z : apart (a.site (j+1)) (w.site (j+1)) 5 := by
    rw [Path.follows,Path.follows]
    exact rise h _ _
  exact distance z d (by interval_cases d <;> decide)
#print axioms shortDistance
#print axioms noPair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
