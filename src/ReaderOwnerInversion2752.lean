import SignLogOwnerNumber2752
import Uniform2754CallsOwner

/-! Invert an adaptive square join and the final tip.
See ReaderOwnerInversion2752.md. -/
noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open ShrincsGolfCandidate.Match (disc)
open Uniform2754.Calls (Width halves)
open Uniform2754.Calls.Wire (rootCount rootQueue rootTickets discovered)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {Q : Type}

theorem indexedFull {V : Type} (xs : List V) {m : ℕ}
    (len : xs.length = m) (nd : xs.Nodup) :
    ∃ f : Fin m → V, xs = List.ofFn f ∧ Function.Injective f := by
  subst m
  exact ⟨xs.get,(List.ofFn_get xs).symm,List.nodup_ofFn.mp (by rw [List.ofFn_get]; exact nd)⟩

theorem builtFull {P : Type} {e : P ↪ Q} {s : Shape} {m : ℕ} (B : Built e s menuDec)
    (old : s.old = m) (cap : s.cap = m) (z : Q → Ans) (xs : List Endpoint)
    (ok : B.tree.evalPhys z = some xs) :
    ∃ f : Fin m → Endpoint, xs = List.ofFn f ∧ Function.Injective f := by
  obtain ⟨nd,lo,hi⟩ := B.tree.phys_spec z xs ok
  rw [B.fits.old,old] at lo
  rw [B.fits.cap,cap] at hi
  exact indexedFull xs (Nat.le_antisymm hi lo) nd

def squareView (l r : Option (List Endpoint)) (n : ℕ) (read : Endpoint × Endpoint → Endpoint) :
    Option (List Endpoint) :=
  match l,r with
  | some xs,some ys =>
    let ps := (disc (fun _ _ => true) xs ys (stopStep xs ys)).take n
    let zs := ps.map read
    if zs.Nodup ∧ n ≤ zs.length then some zs else none
  | _,_ => none

theorem squareView_inv {l r : Option (List Endpoint)} {n : ℕ} {read : Endpoint × Endpoint → Endpoint}
    {xs : List Endpoint} (ok : squareView l r n read = some xs) :
    ∃ a b, l = some a ∧ r = some b ∧
      xs = ((disc (fun _ _ => true) a b (stopStep a b)).take n).map read := by
  cases l with
  | none => cases ok
  | some a =>
    cases r with
    | none => cases ok
    | some b =>
      refine ⟨a,b,rfl,rfl,?_⟩
      unfold squareView at ok
      dsimp only at ok
      split at ok
      · exact (Option.some.inj ok).symm
      · contradiction

theorem orderedSquare {m : ℕ} (l r : Fin m → Endpoint) (n : ℕ)
    (read : Endpoint × Endpoint → Endpoint) :
    ((disc (fun _ _ => true) (List.ofFn l) (List.ofFn r)
        (stopStep (List.ofFn l) (List.ofFn r))).take n).map read =
      ((disc (fun _ _ => true) (List.finRange m) (List.finRange m) (2*m)).take n).map
        (fun ij => read (l ij.1,r ij.2)) := by
  have stop : stopStep (List.ofFn l) (List.ofFn r) = 2*m := by
    rw [stopStep,List.length_ofFn,List.length_ofFn,min_eq_left (by omega)]
  rw [stop,List.ofFn_eq_map,List.ofFn_eq_map,discovered,← List.map_take,List.map_map] <;> rfl

theorem square_inv {s : Shape} (K : Kit Endpoint s menuDec) {m : ℕ}
    (old : s.old = m) (cap : s.cap = m) (n : ℕ) (dec : Ans → Endpoint)
    (low : ∀ a b, dec a = dec b → lowBits 119 a = lowBits 119 b)
    (e : PairSite K.Port Endpoint ↪ Q) (z : Q → Ans) {xs : List Endpoint}
    (ok : ((square K n dec low).build e).tree.evalPhys z = some xs) :
    ∃ l r : Fin m → Endpoint,
      (K.build (lhs (lhs e))).tree.evalPhys z = some (List.ofFn l) ∧
      (K.build (rhs (lhs e))).tree.evalPhys z = some (List.ofFn r) ∧
      Function.Injective l ∧ Function.Injective r ∧
      xs = ((disc (fun _ _ => true) (List.finRange m) (List.finRange m) (2*m)).take n).map
        (fun ij => dec (z (rhs e (l ij.1,r ij.2)))) := by
  let L := K.build (lhs (lhs e))
  let R := K.build (rhs (lhs e))
  change squareView (L.tree.evalPhys z) (R.tree.evalPhys z) n
    (fun ij => dec (z (rhs e ij))) = some xs at ok
  obtain ⟨a,b,ha,hb,eq⟩ := squareView_inv ok
  obtain ⟨l,rfl,il⟩ := builtFull L old cap z a ha
  obtain ⟨r,rfl,ir⟩ := builtFull R old cap z b hb
  exact ⟨l,r,ha,hb,il,ir,eq.trans (orderedSquare l r n _)⟩

theorem tip_inv (w : Width) (e : TipPorts ↪ Q) (z : Q → Ans) {xs : List Label}
    (ok : ((tip (halves w) (rootCount w)).build e).tree.evalPhys z = some xs) :
    ∃ l r : Fin (halves w) → Endpoint,
      ((half (halves w)).build (lhs (lhs e))).tree.evalPhys z = some (List.ofFn l) ∧
      ((half (halves w)).build (rhs (lhs e))).tree.evalPhys z = some (List.ofFn r) ∧
      Function.Injective l ∧ Function.Injective r ∧
      Function.Injective (fun j : Fin (rootCount w) =>
        (l (rootTickets w j).1,r (rootTickets w j).2)) ∧
      xs = ((rootQueue w).take (rootCount w)).map
        (fun ij => labelDec (z (rhs e (l ij.1,r ij.2)))) := by
  let M := (square (half (halves w)) (rootCount w) wideDec wide_low).build e
  change (M.tree.evalPhys z).map (List.map shrink) = some xs at ok
  cases h : M.tree.evalPhys z with
  | none => rw [h] at ok; cases ok
  | some ys =>
    rw [h] at ok
    have out : ys.map shrink = xs := Option.some.inj ok
    obtain ⟨l,r,hl,hr,il,ir,eq⟩ := square_inv (m := halves w) (half (halves w))
      rfl rfl (rootCount w) wideDec wide_low e z h
    refine ⟨l,r,hl,hr,il,ir,?_,?_⟩
    · intro i j equal
      exact (rootTickets w).injective
        (Prod.ext (il (congrArg Prod.fst equal)) (ir (congrArg Prod.snd equal)))
    · rw [← out,eq,List.map_map]
      simp only [Function.comp_def,wideDec,shrink_widen,rootQueue]

#print axioms indexedFull
#print axioms builtFull
#print axioms squareView_inv
#print axioms orderedSquare
#print axioms square_inv
#print axioms tip_inv
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
end
