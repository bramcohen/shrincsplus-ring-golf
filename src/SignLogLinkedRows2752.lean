import VerifierRootWords2752
import VerifierPathFoldModel

/-! Recover the owner leaf using two bounded inductions. See SignLogLinkedRows2752. -/
namespace Alias29.U2752.Verifier.Reference.Selected
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted)
open Descriptors (profileIndex)
open Unary (Node)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def StepsAt (h : Hash) (hd b : Word) (n : ℕ) (R : ℕ → Node) : Prop :=
  ∀ j, j < n → R j = Unary.decode (h (Unary.query hd (Unary.tag b j) (R (j+1)))) 131

theorem StepsAt.run {h : Hash} {hd b : Word} {n : ℕ} {R : ℕ → Node}
    (f : StepsAt h hd b n R) : Unary.ordinary h hd b n (R n) = R 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Unary.ordinary,← f n (Nat.lt_succ_self n)]
    exact ih fun j hj => f j (Nat.lt_succ_of_lt hj)

abbrev Table := ℕ → ℕ → Node

def rowPair (a : Accepted) (A M : Table) (i : ℕ) :=
  if Forward.direction (Forward.route a) i = 0 then (A i 0,M i 0) else (M i 0,A i 0)

structure Rows (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a))
    (A M : Table) : Prop where
  mate : ∀ i, i ≤ 45 → StepsAt h (RingWalk.fields a w).header
    (RingWalk.otherBase a i) (Forward.value a i) (M i)
  mark : ∀ i, i ≤ 45 → (RingWalk.fields a w).mark i = M i (Forward.value a i)
  own : ∀ i, i < 45 → StepsAt h (RingWalk.fields a w).header
    (RingWalk.ownBase a i) (Forward.rowCap i) (A i)
  start : ∀ i, i < 45 → Unary.decode
    (h (RingWalk.request a (RingWalk.fields a w) i (rowPair a A M (i+1)))) 131 =
      A i (Forward.rowCap i)
  guardSteps : StepsAt h (Unpack.tag a) (Unpack.lane a 0) (Forward.value a 46 + 12) (A 45)
  guardStart : Unary.decode (h (Unpack.initialQuery a w.guard.val))
    (if Forward.value a 46 = 22 then 135 else 131) = A 45 (Forward.value a 46 + 12)

variable {h : Hash} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)} {A M : Table}

theorem Rows.ordered (f : Rows h a w A M) (i : ℕ) (hi : i ≤ 45) :
    RingWalk.ordered h a (RingWalk.fields a w) i (A i 0) = rowPair a A M i := by
  simp only [RingWalk.ordered,f.mark i hi,(f.mate i hi).run,rowPair]

theorem Rows.parent (f : Rows h a w A M) (i : ℕ) (hi : i < 45) :
    RingWalk.parent h a (RingWalk.fields a w) i (rowPair a A M (i+1)) = A i 0 := by
  rw [RingWalk.parent,f.start i hi,(f.own i hi).run]

theorem Rows.descend (f : Rows h a w A M) (i : ℕ) (hi : i ≤ 45) :
    RingWalk.descend h a (RingWalk.fields a w) i (A i 0) = rowPair a A M 0 := by
  induction i with
  | zero => exact f.ordered 0 hi
  | succ i ih =>
    rw [RingWalk.descend,f.ordered (i+1) hi,f.parent i hi]
    exact ih (by omega)

theorem Rows.labels (f : Rows h a w A M) :
    RingWalk.labels a w h = rowPair a A M 0 := by
  rw [RingWalk.labels,Unpack.guardResult,f.guardStart,f.guardSteps.run]
  exact f.descend 45 (by decide)

def payloadAt (a : Accepted) (p : Node × Node) (ok : RootWords.Fits p.1 ∧ RootWords.Fits p.2) :
    RootWords.Payload :=
  ⟨OwnerRoot.location a,OwnerRoot.site a,RootWords.encode p.1 ok.1,RootWords.encode p.2 ok.2⟩

theorem Rows.first (f : Rows h a w A M)
    (ok : RootWords.Fits (rowPair a A M 0).1 ∧ RootWords.Fits (rowPair a A M 0).2) :
    PathMerge.parent (RootWords.answer a w h) =
      PathMerge.parent (h (OwnerRoot.request (payloadAt a (rowPair a A M 0) ok))) := by
  have same : ∀ (p : Node × Node) (fit : RootWords.Fits p.1 ∧ RootWords.Fits p.2),
      RingWalk.labels a w h = p → RootWords.payload a w h = payloadAt a p fit := by
    rintro p fit rfl
    rfl
  rw [RootWords.answer,same _ ok f.labels]

#print axioms StepsAt.run
#print axioms Rows.ordered
#print axioms Rows.parent
#print axioms Rows.descend
#print axioms Rows.labels
#print axioms Rows.first
end Alias29.U2752.Verifier.Reference.Selected
