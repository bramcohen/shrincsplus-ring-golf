import SignLogUpperNamed2752

/-! Assign packet indices to all actual HT calls. See SignLogUpperPorts2752.md. -/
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

abbrev Twice (n : ℕ) := Fin n ⊕ (Fin n × Ans)

def nonce {n : ℕ} (le : n ≤ 8) (x : Fin n) : Fin 8 := ⟨x.val,by omega⟩

def firstAt {n : ℕ} (le : n ≤ 8) (j : Fin 1024) : Fin n ↪ Atom where
  toFun x := .first j (nonce le x)
  inj' := by
    intro x y eq
    have h : nonce le x = nonce le y := (Atom.first.inj eq).2
    exact Fin.ext (congrArg (fun u : Fin 8 => u.val) h)

def twiceAt {n : ℕ} (le : n ≤ 8) (j : Fin 1024) : Twice n ↪ Atom :=
  let again : (Fin n × Ans) ↪ Atom :=
    ⟨fun x => .again j (nonce le x.1) x.2, by
      rintro ⟨x,a⟩ ⟨y,b⟩ eq
      obtain ⟨_,eqn,eqa⟩ := Atom.again.inj eq
      exact Prod.ext (Fin.ext (congrArg (fun u : Fin 8 => u.val) eqn)) eqa⟩
  either (firstAt le j) again (by intro x y eq; cases eq)

def plain (j : ℕ) (_ : 0 ≤ block 0 j) (lt : block 0 (j+1) ≤ 512) :
    AtPos (Fin 8) 0 j := by
  simp only [block,Nat.pow_zero,Nat.mul_one] at lt
  let site : Fin 1024 := ⟨j,by omega⟩
  refine ⟨firstAt (Nat.le_refl 8) site, fun _ => ?_, fun _ => Nat.le_refl _⟩
  change j*1 ≤ startLeaf site ∧ startLeaf site < j*1+1
  rw [startLeaf,if_pos (by change j < 960; omega)]
  simp [site]

def deep {n : ℕ} (le : n ≤ 8) (j : ℕ) (_ : 0 ≤ block 0 j)
    (lt : block 0 (j+1) ≤ 960) : AtPos (Twice n) 0 j := by
  simp only [block,Nat.pow_zero,Nat.mul_one] at lt
  let site : Fin 1024 := ⟨j,by omega⟩
  have h : startLeaf site = j := if_pos (by change j < 960; omega)
  refine ⟨twiceAt le site, ?_, ?_⟩
  · rintro (x|y) <;> change block 0 j ≤ startLeaf site ∧ startLeaf site < block 0 j + 2^0 <;>
      simp [h,block]
  · rintro (x|y) <;> exact Nat.le_refl _

def shallow (j : ℕ) (lo : 960 ≤ block 1 j) (hi : block 1 (j+1) ≤ 1024) :
    AtPos (Twice 3) 1 j := by
  unfold block at lo hi
  let site : Fin 1024 := ⟨j+480,by omega⟩
  have h : startLeaf site = block 1 j := by
    unfold startLeaf block
    change (if j+480 < 960 then j+480 else 2*(j+480)-960) = j*2
    split <;> omega
  refine ⟨twiceAt (by decide : 3 ≤ 8) site, ?_, ?_⟩
  · rintro (x|y) <;> change block 1 j ≤ startLeaf site ∧ startLeaf site < block 1 j + 2^1 <;>
      simp [h]
  · rintro (x|y) <;> exact Nat.zero_le _

def finish {A B : Type} {h : ℕ} (L : AtPos A h 0) (R : AtPos B h 1) :
    (A ⊕ B) ↪ Atom := by
  let right := R.reindex (show block h 1 = block h 0 + 2^h by simp [block]) rfl
  exact (L.glue right).run

def numberZero : Ports 0 ↪ Atom :=
  finish (growAt (by decide) plain 8 0 (by decide) (by decide) (by decide))
    (growAt (by decide) plain 8 1 (by decide) (by decide) (by decide))

def numberOne : Ports 1 ↪ Atom :=
  let D := deep (by decide : 3 ≤ 8)
  let L := growAt (by decide) D 9 0 (by decide) (by decide) (by decide)
  let a := growAt (by decide) D 8 2 (by decide) (by decide) (by decide)
  let b := growAt (by decide) D 7 6 (by decide) (by decide) (by decide)
  let c := growAt (by decide) D 6 14 (by decide) (by decide) (by decide)
  let d := growAt (by decide) shallow 5 15 (by decide) (by decide) (by decide)
  let u := combine 6 7 (by decide) (by decide) c d
  let v := combine 7 3 (by decide) (by decide) b u
  finish L (combine 8 1 (by decide) (by decide) a v)

def numberTwo : Ports 2 ↪ Atom :=
  let D := deep (by decide : 8 ≤ 8)
  finish (growAt (by decide) D 8 0 (by decide) (by decide) (by decide))
    (growAt (by decide) D 8 1 (by decide) (by decide) (by decide))

def number (k : Fin 3) : Ports k ↪ Atom :=
  match k with
  | 0 => numberZero
  | 1 => numberOne
  | 2 => numberTwo

end Uniform2752.GiveUp.LogRows.Orders.UpperModel
end
