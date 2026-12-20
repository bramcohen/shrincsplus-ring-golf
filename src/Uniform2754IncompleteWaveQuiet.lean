import Uniform2754IncompleteWaveYoung
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Partial
variable {a w : Path} {i j s : ℕ} {x : ℤ}

theorem quietAfter (m : markAt a w i j x) (l : j ≤ 8)
    (edge : x < size j ∨ j = 0) (first : x = size j →
      (Reentry.event a w (i+1)).arrival = false)
    (u : s ≤ 8) : Reentry.event a w (i+1+s) = .silent := by
  induction s with
  | zero =>
    rw [Nat.add_zero]
    have prior := eventCarry a w i
    rw [sameSilent m l] at prior
    have fresh : (Reentry.event a w (i+1)).arrival ≠ true := by
      intro active
      rw [arrivalEq] at active
      have eq := ((returnUsed (h:=0) m l active).resolve_right (by omega)).2
      rw [←arrivalEq] at active
      rw [first eq] at active
      contradiction
    cases e : Reentry.event a w (i+1) <;>
      simp [e,Event.live,Event.central,Event.arrival] at prior fresh ⊢
  | succ s ih =>
    have prior := eventCarry a w (i+1+s)
    rw [ih (by omega)] at prior
    have fresh : (Reentry.event a w (i+1+(s+1))).arrival ≠ true := by
      intro active
      rw [arrivalEq] at active
      have eq := returnUsed m l active
      omega
    rw [Nat.add_assoc (i+1) s 1] at prior
    cases e : Reentry.event a w (i+1+(s+1)) <;>
      simp [e,Event.live,Event.central,Event.arrival] at prior fresh ⊢

theorem youngQuiet (m : markAt a w i j x) (l : j ≤ 8)
    (edge : x < size j ∨ j = 0) (first : x = size j →
      (Reentry.event a w (i+1)).arrival = false)
    (prior : i-s+j ≤ 8) (later : s ≤ i+9) : Reentry.event a w s = .silent := by
  rcases le_or_gt s i with le | gt
  · exact priorSilent m l le prior
  obtain ⟨d,rfl⟩ : ∃ d, s = i+1+d := ⟨s-(i+1),by omega⟩
  exact quietAfter m l edge first (by omega)

#print axioms youngQuiet
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
