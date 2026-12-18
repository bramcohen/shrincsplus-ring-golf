import Uniform2754HighSourceOrbitFlip
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch Deck Paths PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable (s : Shape) (f : FrameOf) (k : Fin 3) (t : ℕ)
def right (x : Ticket) := marker f k t s.b (1024+size s.b) x
def tight : Prefix s f k t where
  A := (starts s f k t).A
  B := (starts s f k t).B
  C := fun x => right s f k t x ∧ Event.turn x (t+s.b)=f.turnBit false
  atA := (starts s f k t).atA
  atB := (starts s f k t).atB
  atC := fun x h => spent s f k t x h.1 h.2

theorem tightPast : keeps (tight s f k t) := by
  intro u a x y e
  have b := u.enough
  have l : s.b ≤ 1 := by cases s <;> decide
  cases a with
  | A => exact startPast (s:=s) (f:=f) (k:=k) u .A x y e
  | B => exact startPast (s:=s) (f:=f) (k:=k) u .B x y e
  | C =>
    simp only [prep,atSeat,tight,right,marker]
    have bit : Event.turn x (t+s.b)=Event.turn y (t+s.b) :=
      e.2.1 ⟨t+s.b,by omega⟩ (by simp only [Fin.lt_def];omega)
    rw [knownSite k e (t+s.b) (by omega),bit]

theorem stepInjective (a : Site) : Function.Injective (step a) := by
  intro b c e
  have m := congrArg Fin.val e
  cases b <;> cases c <;> simp only [step,Bool.toNat_false,Bool.toNat_true] at m <;> first | rfl | omega

theorem tightRole {d : ℕ} {r : Site} (lo : 2≤d) (hi : t+d≤44)
    (a : d≤9 → aimed (orient f.reverse f.site.val r.val d) d) :
    Role (tight s f k t) d r := by
  have g := startRole s f k t lo hi a
  refine ⟨lo,hi,a,g.freeA,g.freeB,?_⟩
  intro x b h
  let y := Window.rewriteBits k (t+d-min 11 (t+d-(t+(s.b+1)))) x b
  have l : s.b ≤ 1 := by cases s <;> decide
  have eq (j : ℕ) (hj : j ≤ t+(s.b+1)) :
      (Event.path k y).site j=(Event.path k x).site j := by
    unfold y
    rw [←drawSite k _ _ (by omega),Window.rewriteBits,Equiv.apply_symm_apply]
    rw [Window.patchStart _ _ _ _ _ (by omega),drawSite k _ _ (by omega)]
  have m := eq (t+s.b) (by omega)
  have n := eq (t+s.b+1) (by omega)
  rw [Path.follows,Path.follows,m] at n
  have z : Event.turn y (t+s.b)=Event.turn x (t+s.b) := stepInjective _ n
  change right s f k t y ∧ Event.turn y (t+s.b)=f.turnBit false
  unfold right marker
  rw [m,z]
  exact h
#print axioms tightPast
#print axioms tightRole
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
