import SignLogUpperShape2752

/-! Construct disjoint upper subtrees from one embedding of their ports. -/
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

#print axioms short_mod
#print axioms short_low
end Uniform2752.GiveUp.LogRows.Orders.UpperModel
end
