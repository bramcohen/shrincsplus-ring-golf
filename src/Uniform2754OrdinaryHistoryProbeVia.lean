import Uniform2754OrdinaryHistoryProbeSwap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


def through (x : Site) (v : Bits 4) : ℕ → Site
  | 0 => x
  | n+1 => step (through x v n) (if h : n<4 then v ⟨n,h⟩ else false)

variable (k : Fin 3) (i : Fin 11) (c : Core k) (r : Ticket) (D : Finset Atom)

theorem throughEq (n : ℕ) (hn : n ≤ 4) :
    (routeOf k c).site (4*i.val+n) =
    through ((routeOf k c).site (4*i.val)) (letter k i c) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc,Path.follows,ih (by omega),through,dif_pos (by omega : n<4)]
    exact congrArg (step _) (letterDir k i c ⟨n,by omega⟩)

def transferRate (x : Site) (v : Bits 4) :=
  avg fun z : Fin (radix i.val) => Masks.ind (∀ d : Fin 4, let t := 4*i.val+d.val
    safeTurn k r D t (through x v d.val) (v d) (digitAt _ z t))

theorem rateAt :
    clearRate k r D (routeOf k c) i =
    transferRate k i r D ((routeOf k c).site (4*i.val)) (letter k i c) := by
  apply congrArg avg
  funext z
  apply congrArg Masks.ind
  apply propext
  apply forall_congr'
  intro d
  dsimp only
  rw [letterDir k i c d,throughEq k i c d.val (by omega)]

theorem older (v : Bits 4) {a : Fin 11} (ha : a.val < i.val) :
    clearRate k r D (routeOf k (redraw k i c v)) a = clearRate k r D (routeOf k c) a := by
  rw [rateAt,rateAt,redrawPos _ _ _ _ _ (by omega)]
  have e : letter k a (redraw k i c v) = letter k a c := by
    funext d
    rw [←letterDir,←letterDir,redrawPast _ _ _ _ _ (by omega)]
  rw [e]

def via (F : Site → ℚ) (x : Site) :=
  avg fun v : Bits 4 => transferRate k i r D x v * F (through x v 4)

#print axioms rateAt
#print axioms older
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
