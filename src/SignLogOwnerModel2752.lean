import SignLogOwnerDecoder2752

/-! Fixed owner model before sampling any menu replies.
See SignLogOwnerModel2752.md. -/
noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Uniform2754.Shortage (profile)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {s : Shape}

def seven (K : Kit Endpoint s menuDec) (same : s.old = s.cap) (done : s.extra = []) :
    Kit Endpoint (chain s) menuDec :=
  let a := K.unary same done menuDec menu_low
  let b := a.unary same done menuDec menu_low
  let c := b.unary same done menuDec menu_low
  let d := c.unary same done menuDec menu_low
  let e := d.unary same done menuDec menu_low
  let f := e.unary same done menuDec menu_low
  f.unary same done menuDec menu_low

def square (K : Kit Endpoint s menuDec) (n : ℕ) (dec : Ans → Endpoint)
    (low : ∀ a b, dec a = dec b → lowBits 119 a = lowBits 119 b) :
    Kit Endpoint (.join 0 n n s) dec :=
  K.pair (b := 0) (by decide) (fun _ _ => true) n n le_rfl
    (fun a b => by
      have e : lowBits 0 a = lowBits 0 b := Subsingleton.elim (α := Fin 1) _ _
      exact (decide_eq_true e).symm) dec low

def quarter := seven (Kit.single 5 menuDec menu_low) rfl rfl

def half (h : ℕ) := seven (square quarter h menuDec menu_low) rfl
  (by rw [Shape.extra,if_pos rfl])

def tipShape (h n : ℕ) : Shape :=
  .join 0 n n (chain (.join 0 h h (chain (.leaf 5))))

def tip (h n : ℕ) : Kit Label (tipShape h n) labelDec :=
  let K := (square (half h) n wideDec wide_low).map shrink widen wide_inverse
  { Port := K.Port
    build := fun e =>
      let X := K.build e
      ⟨X.tree,X.fits,X.inside,X.decoder.trans (funext fun a => shrink_widen (labelDec a))⟩ }

def branch (K : Kit Label s labelDec) (b : ℕ) (hb : b ≤ 120)
    (o n : ℕ) (le : o ≤ n) : Kit Label (.join b o n s) labelDec :=
  K.pair (b := b) (by omega) (compareLow b) o n le (compare_eq hb) labelDec label_low

def bottom (u : ℕ) (K : Kit Label s labelDec) :
    Kit Label (if u = 16 then s else if u = 32 then .join 8 162 162 s
      else .join 4 162 162 (.join 8 77 77 s)) labelDec := by
  split
  · exact K
  split
  · exact branch K 8 (by decide) 162 162 le_rfl
  · exact branch (branch K 8 (by decide) 77 77 le_rfl) 4 (by decide) 162 162 le_rfl

def ownerKit (u : ℕ) : Kit Label (ownerSide u) labelDec :=
  let h := if u = 16 then 25 else if u = 32 then 17 else 15
  let n := if u = 16 then 616 else if u = 32 then 274 else 211
  let l := bottom u (tip h n)
  let a := branch l (if u = 16 then 8 else 4) (by split <;> decide) 1183 1250 (by decide)
  let b := branch a 9 (by decide) 2319 2640 (by decide)
  branch b 9 (by decide) 9667 12250 (by decide)

abbrev Ports (u : ℕ) := (ownerKit u).Port ⊕ (ownerKit u).Port

theorem mod_root {P Q : Type} {e : P ↪ Q} (X : Built e s labelDec) (a : Ans) :
    (X.tree.outDec a).val % 2^120 % Uniform2752.CapRowBounds.rowMod 0 =
      Uniform2752.CapRowBounds.label120 (Uniform2752.CapRowBounds.rowMod 0) a := by
  rw [X.decoder,label_mod]
  rfl

def model {Q : Type} (u : ℕ) (e : Ports u ↪ Q) : RootModel Q Label 0 :=
  let L := (ownerKit u).build (lhs e)
  let R := (ownerKit u).build (rhs e)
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

theorem model_events {Q : Type} [Fintype Q] [DecidableEq Q]
    {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64) (e : Ports u ↪ Q) :
    CapEvents 0 (model u e).rootOf (model u e).ovfOf :=
  events (model u e) hu ((ownerKit u).build (lhs e)).fits ((ownerKit u).build (rhs e)).fits

#print axioms mod_root
#print axioms model_events
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
end
