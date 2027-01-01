import SignLogLinkedRows2752

/-! See ReaderOwnerRows2752.md. -/
namespace Alias29.U2752.Verifier.Reference.Selected
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted)
open Descriptors (profileIndex)
open Unary (Node)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

theorem stepsExist (h : Hash) (hd b : Word) (n : ℕ) (x : Node) :
    ∃ R, StepsAt h hd b n R ∧ R n = x := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => x, fun _ hj => (Nat.not_lt_zero _ hj).elim, rfl⟩
  | succ n ih =>
    obtain ⟨R,step,last⟩ := ih (Unary.decode (h (Unary.query hd (Unary.tag b n) x)) 131)
    refine ⟨fun j => if j = n+1 then x else R j, ?_, if_pos rfl⟩
    intro j hj
    try dsimp only
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · rw [if_neg (by omega), if_pos rfl]
      exact last
    · rw [if_neg (by omega), if_neg (by omega)]
      exact step j lt

variable (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a))

structure OwnSuffix (M A : Table) (k : ℕ) : Prop where
  own : ∀ i, k ≤ i → i < 45 → StepsAt h (RingWalk.fields a w).header
    (RingWalk.ownBase a i) (Forward.rowCap i) (A i)
  start : ∀ i, k ≤ i → i < 45 → Unary.decode
    (h (RingWalk.request a (RingWalk.fields a w) i (rowPair a A M (i+1)))) 131 =
      A i (Forward.rowCap i)
  guardSteps : StepsAt h (Unpack.tag a) (Unpack.lane a 0) (Forward.value a 46 + 12) (A 45)
  guardStart : Unary.decode (h (Unpack.initialQuery a w.guard.val))
    (if Forward.value a 46 = 22 then 135 else 131) = A 45 (Forward.value a 46 + 12)

theorem suffixExist (M : Table) (d k : ℕ) (depth : k+d = 45) :
    ∃ A, OwnSuffix h a w M A k := by
  induction d generalizing k with
  | zero =>
    obtain ⟨R,steps,last⟩ := stepsExist h (Unpack.tag a) (Unpack.lane a 0)
      (Forward.value a 46 + 12) (Unary.decode (h (Unpack.initialQuery a w.guard.val))
        (if Forward.value a 46 = 22 then 135 else 131))
    exact ⟨fun _ => R, fun i lo hi => by omega, fun i lo hi => by omega, steps, last.symm⟩
  | succ d ih =>
    obtain ⟨A,old⟩ := ih (k+1) (by omega)
    obtain ⟨R,steps,last⟩ := stepsExist h (RingWalk.fields a w).header (RingWalk.ownBase a k)
      (Forward.rowCap k) (Unary.decode
        (h (RingWalk.request a (RingWalk.fields a w) k (rowPair a A M (k+1)))) 131)
    let B : Table := fun i => if i = k then R else A i
    have here : B k = R := if_pos rfl
    have above (i : ℕ) (gt : k < i) : B i = A i := if_neg (by omega)
    have same (i : ℕ) (gt : k < i) : rowPair a B M i = rowPair a A M i := by
      rw [rowPair,rowPair,above i gt]
    refine ⟨B,?_,?_,?_,?_⟩
    · intro i lo hi
      rcases Nat.eq_or_lt_of_le lo with rfl|gt
      · rw [here]
        exact steps
      · rw [above i gt]
        exact old.own i gt hi
    · intro i lo hi
      rw [same (i+1) (by omega)]
      rcases Nat.eq_or_lt_of_le lo with rfl|gt
      · rw [here]
        exact last.symm
      · rw [above i gt]
        exact old.start i gt hi
    · rw [above 45 (by omega)]
      exact old.guardSteps
    · rw [above 45 (by omega)]
      exact old.guardStart

theorem rowsExist : ∃ A M : Table, Rows h a w A M := by
  choose M steps last using fun i => stepsExist h (RingWalk.fields a w).header
    (RingWalk.otherBase a i) (Forward.value a i) ((RingWalk.fields a w).mark i)
  obtain ⟨A,f⟩ := suffixExist h a w M 45 0 rfl
  exact ⟨A,M,fun i _ => steps i,fun i _ => (last i).symm,fun i => f.own i (Nat.zero_le _),
    fun i => f.start i (Nat.zero_le _),f.guardSteps,f.guardStart⟩

#print axioms stepsExist
#print axioms suffixExist
#print axioms rowsExist
end Alias29.U2752.Verifier.Reference.Selected
