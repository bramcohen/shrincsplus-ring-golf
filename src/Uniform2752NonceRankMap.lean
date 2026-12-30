import Uniform2752NonceTrail

/-! Index the ordered quarter and half labels by real packet sites and nonce slots. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

abbrev Owner (p : P) := Fin (width p).owners
abbrev Rank (p : P) (s : Fin 6) := Fin ((width p).length s)

variable {p : P} (o : Owner p) {s : Fin 6}

theorem ownerLt : o.val < owners p := (ownerCount p) ▸ o.isLt

def qs (s : Fin 6) (h : 2 ≤ s.val) : Sites p :=
  ⟨4*o.val + (s.val-2),by have := ownerLt o; omega⟩

def hs (s : Fin 6) (h : s.val < 2) : Fin 128 :=
  ⟨2*o.val + s.val,by have := ownerLt o; rcases owner_cases p with e|e|e <;> omega⟩

theorem short (w : Width) (s : Fin 6) (h : 2 ≤ s.val) : w.length s ≤ 5 := by
  cases w <;> simp [Width.length,show ¬s.val < 2 by omega] <;> split <;> omega

def cell (h : 2 ≤ s.val) (i : Rank p s) : Nonces p :=
  (qs o s h,⟨i.val,lt_of_lt_of_le i.isLt (short _ _ h)⟩)

def branchSite (h : s.val < 2) (b : Bool) :=
  qs o (Width.child s h b) (by simp only [Width.child]; omega)

def branchCell (h : s.val < 2) (i : Rank p s) (b : Bool) : Nonces p :=
  cell o (s := Width.child s h b) (by simp only [Width.child]; omega)
    ⟨Width.coord i.val b,Width.fits _ _ h i b⟩

theorem branchOff (h : s.val < 2) (i j : Rank p s) (b : Bool) :
    branchCell o h i (!b) ≠ branchCell o h j b := by
  intro eq
  have e := congrArg (fun a : Nonces p => a.1.val) eq
  cases b <;> simp [branchCell,cell,qs,Width.child] at e <;> omega

theorem differing (i j : Rank p s) (lt : i.val < j.val) :
    ∃ b, Width.coord i.val b ≠ Width.coord j.val b := by
  have cap (w : Width) (r : Fin 6) : w.length r ≤ 25 := by
    revert r
    cases w <;> decide +kernel
  by_contra! hn
  have a := Width.inverse ⟨i.val,lt_of_lt_of_le i.isLt (cap _ _)⟩
  have c := Width.inverse ⟨j.val,lt_of_lt_of_le j.isLt (cap _ _)⟩
  dsimp only at a c
  rw [hn false,hn true,c] at a
  exact (ne_of_lt lt) a.symm

variable (H : Ring → Word) (v : Tuple p)

def qValue (h : 2 ≤ s.val) (i : Rank p s) (d : ℕ) :=
  eval H (trail p 1 (siteIndex p (qs o s h)) d) (project (v (cell o h i)))

def endValue (h : s.val < 2) (i : Rank p s) (b : Bool) :=
  eval H (trail p 1 (siteIndex p (branchSite o h b)) 7) (project (v (branchCell o h i b)))

def pairRead (h : s.val < 2) (i : Rank p s) :=
  joinPacket p (hs o s h) (endValue o H v h i false) (endValue o H v h i true)

def hValue (h : s.val < 2) (i : Rank p s) (d : ℕ) :=
  eval H (trail p 0 (halfSite (hs o s h)) d) (project (H (pairRead o H v h i)))

def labels (p : P) (H : Ring → Word) : Lists p :=
  fun v o s d i => if h : s.val < 2 then hValue o H v h i d.val
    else qValue o H v (Nat.le_of_not_lt h) i d.val

theorem tipValue (h : s.val < 2) (i : Rank p s) (b : Bool) :
    Width.tip (labels p H v) o s h i b = endValue o H v h i b := by
  have hn : ¬ (Width.child s h b).val < 2 := by simp only [Width.child]; omega
  unfold Width.tip labels
  rw [dif_neg hn]
  rfl

#print axioms ownerLt
#print axioms short
#print axioms branchOff
#print axioms differing
#print axioms tipValue
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
