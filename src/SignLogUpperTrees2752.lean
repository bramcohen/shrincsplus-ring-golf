import SignLogUpperKit2752

/-! Concrete HT trees. The HT1 nodes 248 through 255 stop one level early. -/
noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.UpperModel
open Alias29.Shortage (Ans)
open Uniform2752.JoinTails (Fixed Site widths moduli)
open Uniform2752.CountScreen (data)
open Uniform2752.CapRowBounds (rowMod label120)
open ShrincsGolfCandidate.Match (cntS)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
open OwnerModel (labelDec label_mod label_low lhs rhs separate includeBoth)

def sideSlots (k : Fin 3) : ℕ :=
  match k.val with
  | 0 => 49112
  | 1 => 52968
  | _ => 52580

def sideShape (k : Fin 3) : Shape :=
  level k 1 (oldWidth (k.val + 1)) (width (k.val + 1)) (sideSlots k)
    (if k.val = 0 then extraHT else [])

def fixedStep {p : List (ℕ × ℕ)} {c t : ℕ} (k : Fin 3) (d : Fin 8)
    (A B : Kit (level k (d.val + 1) ((widths k).get d.succ) c t p) labelDec) :
    Kit (nextShape k d ((widths k).get d.castSucc) c t p) labelDec :=
  charged k d A B _ le_rfl (fun ne => False.elim (ne rfl))

def htZero : Kit (sideShape 0) labelDec :=
  let z := upgrade 0 8 (square single 64 (by decide)) 80 le_rfl
  let a := fixedStep 0 7 z z
  let b := fixedStep 0 6 a a
  let c := fixedStep 0 5 b b
  let d := fixedStep 0 4 c c
  let f := fixedStep 0 3 d d
  let g := charged 0 2 f f 2540 (by decide) (fun _ => rfl)
  charged 0 1 g g 11800 (by decide) (fun _ => rfl)

def htOne (right : Bool) : Kit (sideShape 1) labelDec :=
  let u := square (double 3) 9 (by decide)
  let z := upgrade 1 8 (square u 69 (by decide)) 111 le_rfl
  let a := fixedStep 1 7 z z
  let b := fixedStep 1 6 a a
  let c := fixedStep 1 5 b b
  let d := fixedStep 1 4 c c
  let x := upgrade 1 7 (square u 81 (by decide)) 303 (by decide)
  let y := fixedStep 1 6 x x
  let w := fixedStep 1 5 y y
  let v := fixedStep 1 4 w w
  let f := fixedStep 1 3 d d
  let g := fixedStep 1 3 d (if right then v else d)
  let h := fixedStep 1 2 f f
  let j := fixedStep 1 2 f g
  fixedStep 1 1 h j

def htTwo : Kit (sideShape 2) labelDec :=
  let z := upgrade 2 8 (square (double 8) 64 (by decide)) 96 le_rfl
  let a := fixedStep 2 7 z z
  let b := fixedStep 2 6 a a
  let c := fixedStep 2 5 b b
  let d := fixedStep 2 4 c c
  let f := fixedStep 2 3 d d
  let g := fixedStep 2 2 f f
  fixedStep 2 1 g g

def side (k : Fin 3) (right : Bool) : Kit (sideShape k) labelDec :=
  match k with
  | 0 => htZero
  | 1 => htOne right
  | 2 => htTwo

abbrev Ports (k : Fin 3) := (side k false).Port ⊕ (side k true).Port

def index (k : Fin 3) : Fin 4 := ⟨k.val + 1, by omega⟩

variable {Q : Type}

theorem mod_root {P : Type} {e : P ↪ Q} {k : Fin 3} (X : Built e (sideShape k) labelDec)
    (a : Ans) : (X.tree.outDec a).val % 2^120 % rowMod (index k).val =
      label120 (rowMod (index k).val) a := by
  rw [X.decoder,label_mod]
  rfl

def model (k : Fin 3) (e : Ports k ↪ Q) : RootModel Q Label (index k) :=
  let L := (side k false).build (lhs e)
  let R := (side k true).build (rhs e)
  { left := L.tree
    right := R.tree
    disjoint := separate e L.inside R.inside
    left_old := L.fits.old
    right_old := R.fits.old
    left_new := L.fits.cap
    right_new := R.fits.cap
    toLabel := Function.Embedding.refl _
    label_mod_left := mod_root L
    label_mod_right := mod_root R }

theorem slot_bound (k : Fin 3) : (sideShape k).slots ≤ 65536 := by
  revert k
  decide +kernel

variable [Fintype Q] [DecidableEq Q]

theorem events (k : Fin 3) (M : RootModel Q Label (index k))
    (l : Fits M.left (sideShape k)) (r : Fits M.right (sideShape k)) :
    CapEvents (index k) M.rootOf M.ovfOf := by
  have rep := repeat_bound M (l.slots.trans (slot_bound k)) (r.slots.trans (slot_bound k))
  have bl : Tracked k 1 M.left ∧ M.left.outDec = labelDec := l.base
  have br : Tracked k 1 M.right ∧ M.right.outDec = labelDec := r.base
  have upper := root_upper (i := index k) k rfl M bl.1 br.1
  fin_cases k
  · exact RootModel.capEvents_ht0 M (rep.trans (by decide +kernel)) upper (l.extra M.eL) (r.extra M.eR)
  · exact RootModel.capEvents_ht12 0 M rep upper
  · exact RootModel.capEvents_ht12 1 M rep upper

theorem model_events (k : Fin 3) (e : Ports k ↪ Q) :
    CapEvents (index k) (model k e).rootOf (model k e).ovfOf :=
  events k (model k e) ((side k false).build (lhs e)).fits ((side k true).build (rhs e)).fits

#print axioms mod_root
#print axioms slot_bound
#print axioms events
#print axioms model_events
end Uniform2752.GiveUp.LogRows.Orders.UpperModel
end
