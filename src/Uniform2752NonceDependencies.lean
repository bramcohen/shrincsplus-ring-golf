import Uniform2752NonceCheckedObservation
import Uniform2752NonceVisitMembers
import Uniform2752NonceDirectGate
import Uniform2752NonceCellRow

/-! Only present ranks supply dependencies. See NonceCheckedObservation2752. -/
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

open _root_.Alias29.U2752.MaskClasses (row2752)
open RiscvZkvm.Rv64

namespace Ordered
def publicAt (p : P) (q : Query) :=
  Installed.DirectGate.Direct q ∧ row2752 q = some (.leaf p)

theorem publicAway {z p : P} {q : Query} (h : publicAt p q) (ne : z ≠ p) : Away z q :=
  fun e => ne (Uniform2752.Reuse.Mask.Addr.leaf.inj (Option.some.inj (e.symm.trans h.2)))

def dependency {p : P} (l : Width.Labels (width p) Alphabet) (o : Owner p)
    (t : Fin 6) (i : Rank p t) (k : Option (Fin 7)) : Ring :=
  if h : t.val < 2 then
    match k with
    | none => joinPacket p (hs o t h) (Width.tip l o t h i false) (Width.tip l o t h i true)
    | some d => stepPort p 0 (halfSite (hs o t h)) d.val (l o t ⟨d.val,by omega⟩ i)
  else
    match k with
    | none => packets p (fun _ => (0,0)) (cell o (Nat.le_of_not_lt h) i)
    | some d => stepPort p 1 (siteIndex p (qs o t (Nat.le_of_not_lt h))) d.val
        (l o t ⟨d.val,by omega⟩ i)

variable {p : P} {l m : Width.Labels (width p) Alphabet} {a : Snapshot p}

def allowed (l : Width.Labels (width p) Alphabet) (a : Snapshot p) (q : Query) :=
  publicAt p q ∨ ∃ o t i k, a.present o t i ∧ q = ringQuery (dependency l o t i k)

theorem dependencyEq (same : ∀ o t d i, a.present o t i → l o t d i = m o t d i)
    {o : Owner p} {t : Fin 6} {i : Rank p t} (mem : a.present o t i) (k : Option (Fin 7)) :
    dependency l o t i k = dependency m o t i k := by
  unfold dependency
  by_cases h : t.val < 2
  · rw [dif_pos h,dif_pos h]
    cases k with
    | none =>
      have tip (b : Bool) : Width.tip l o t h i b = Width.tip m o t h i b :=
        same o _ 7 (branchIndex h i b) (Snapshot.presentBranch h i mem b)
      try dsimp only
      rw [tip,tip]
    | some d =>
      try dsimp only
      rw [same o t _ i mem]
  · rw [dif_neg h,dif_neg h]
    cases k with
    | none => rfl
    | some d =>
      try dsimp only
      rw [same o t _ i mem]

theorem allowedOf (same : ∀ o t d i, a.present o t i → l o t d i = m o t d i)
    {q : Query} (hit : allowed l a q) : allowed m a q := by
  rcases hit with pub | ⟨o,t,i,k,mem,rfl⟩
  · exact .inl pub
  · exact .inr ⟨o,t,i,k,mem,congrArg ringQuery (dependencyEq same mem k)⟩

theorem replayAllowed {h g : Hash} {b : MachineState} {U V : Prop}
    (ok : checked p h b U (allowed l) = some a) (upper : V)
    (same : ∀ o t d i, a.present o t i → l o t d i = m o t d i)
    (words : ∀ q, allowed l a q → h q = g q) :
    checked p g b V (allowed m) = some a :=
  checkedReplay ok upper fun q hq => ⟨words q hq,allowedOf same hq⟩

#print axioms publicAway
#print axioms dependencyEq
#print axioms allowedOf
#print axioms replayAllowed
end Ordered
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
