import SignLogUpperShape2752

noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.UpperModel
open Alias29.Shortage (Ans)
open Uniform2752.JoinTails (Fixed Site widths moduli)
open Uniform2752.CountScreen (data)
open Uniform2752.CapRowBounds (rowMod label120)
open ShrincsGolfCandidate.Match (cntS)
open scoped Classical
set_option autoImplicit false
open OwnerModel (labelDec label_mod label_low lhs rhs separate includeBoth)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

section
structure Built {P Q : Type} (e : P ↪ Q) (s : Shape) (dec : Ans → Label) where
  tree : TreeModel Q Label
  fits : Fits tree s
  inside : tree.region ⊆ Set.range e
  decoder : tree.outDec = dec

structure Kit (s : Shape) (dec : Ans → Label) where
  Port : Type
  build : ∀ {Q : Type} (e : Port ↪ Q), Built e s dec

def shortDec (a : Ans) : Label :=
  ⟨a.toNat % 2^119 + (a.extractLsb' 128 64).toNat % 131 * 2^119, by omega⟩

theorem short_mod (a : Ans) : (shortDec a).val % 2^119 = (lowBits 119 a).val :=
  (Nat.add_mul_mod_self_right (a.toNat % 2^119)
    ((a.extractLsb' 128 64).toNat % 131) (2^119)).trans (Nat.mod_mod _ _)

theorem short_low (a b : Ans) (h : shortDec a = shortDec b) :
    lowBits 119 a = lowBits 119 b := by
  apply Fin.ext
  rw [← short_mod, ← short_mod, h]

def single : Kit (full 8 8) labelDec where
  Port := Fin 8
  build e :=
    let M := TreeModel.singleTip 8 e labelDec label_low
    have fit : Fits M (full 8 8) :=
      ⟨Nat.le_refl 8, rfl, rfl, fun _ h => h, fun e => M.unchanged_extraShort_empty e⟩
    ⟨M, fit, Set.Subset.rfl, rfl⟩

def double (n : ℕ) : Kit (full n (n + n)) shortDec where
  Port := Fin n ⊕ (Fin n × Ans)
  build e :=
    let pkt := fun (j : Fin n) (a : Ans) => rhs e (j,a)
    have inj : ∀ j k a b, pkt j a = pkt k b → j = k :=
      fun _ _ _ _ eq => congrArg Prod.fst ((rhs e).injective eq)
    have sep : ∀ j k a, lhs e j ≠ pkt k a := by
      intro j k a eq
      have bad : Sum.inl j = (Sum.inr (k,a) : Fin n ⊕ (Fin n × Ans)) := e.injective eq
      cases bad
    let M := TreeModel.doubleTip n (lhs e) pkt inj sep shortDec short_low
    have fit : Fits M (full n (n + n)) :=
      ⟨Nat.le_refl _, rfl, rfl, fun _ h => h, fun u => M.unchanged_extraShort_empty u⟩
    have sub : M.region ⊆ Set.range e := by
      rintro q (⟨j, rfl⟩|⟨j, a, rfl⟩)
      · exact ⟨.inl j, rfl⟩
      · exact ⟨.inr (j,a), rfl⟩
    ⟨M, fit, sub, rfl⟩

variable {s : Shape} {dec : Ans → Label} {c t : ℕ}

def pair (A B : Kit s dec) (agree : Label → Label → Bool) (o n : ℕ)
    (le : o ≤ n) (out : Shape)
    (ok : ∀ {Q : Type} {L R : TreeModel Q Label}, Fits L s → Fits R s →
      ∀ (apart : Disjoint L.region R.region) (pkt : Label × Label ↪ Q)
        (away : Disjoint (L.region ∪ R.region) (Set.range pkt)),
      Fits (TreeModel.joinNode agree o n le L R apart pkt away labelDec label_low) out) :
    Kit out labelDec where
  Port := (A.Port ⊕ B.Port) ⊕ (Label × Label)
  build e :=
    let L := A.build (lhs (lhs e))
    let R := B.build (rhs (lhs e))
    have apart := separate (lhs e) L.inside R.inside
    have first := includeBoth (lhs e) L.inside R.inside
    have away := separate e first Set.Subset.rfl
    ⟨TreeModel.joinNode agree o n le L.tree R.tree apart (rhs e) away labelDec label_low,
      ok L.fits R.fits apart (rhs e) away, includeBoth e first Set.Subset.rfl, rfl⟩

def square (A : Kit (full c t) dec) (n : ℕ) (le : n ≤ c * c) :
    Kit (full n (t + t + n)) labelDec :=
  pair A A (fun _ _ => true) n n le_rfl _ (fun l r => all_join l r n le)

def upgrade (k : Fin 3) (d : ℕ) (A : Kit (full c t) labelDec) (b : ℕ) (le : t ≤ b) :
    Kit (level k d c c b []) labelDec where
  Port := A.Port
  build e :=
    let X := A.build e
    ⟨X.tree, X.fits.upgrade X.decoder d b le, X.inside, X.decoder⟩

def charged {p : List (ℕ × ℕ)} (k : Fin 3) (d : Fin 8)
    (A B : Kit (level k (d.val + 1) ((widths k).get d.succ) c t p) labelDec)
    (n : ℕ) (le : (widths k).get d.castSucc ≤ n)
    (chg : (widths k).get d.castSucc ≠ n → (moduli k).get d = 512) :
    Kit (nextShape k d n c t p) labelDec :=
  pair A B (agreeAt ((moduli k).get d)) _ n le _ (fun l r => charged_join k d l r n le chg)
end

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

end Uniform2752.GiveUp.LogRows.Orders.UpperModel
end
