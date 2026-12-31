import SignLogReaderFields2752

/-! Complete post-write observations in reverse chronological order.
See SignLogReaderJoint2752 §3. -/
namespace Alias29.U2752.SignerLog.Reader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.PackValue
open Alias29.U2752.Wire (fields Sig2752)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

/-- An arbitrary starting buffer is allowed. Each event reads all
limbs after the store, even when the store changed just one. -/
inductive Trace : List (Nat × Nat) → Memory → Prop where
  | start (m : Memory) : Trace [] m
  | step {xs : List (Nat × Nat)} {m u : Memory} {i v : Nat}
      (tail : Trace xs m) (post : (triple u i).toNat = v)
      (other : ∀ k < 180, k ≠ i → ∀ j < 3,
        u (addr k + BitVec.ofNat 64 (8*j)) = m (addr k + BitVec.ofNat 64 (8*j))) :
      Trace ((i,v)::xs) u

variable {m : Memory} {i v : Nat} {xs : List (Nat × Nat)}

theorem Trace.latest {before after : List (Nat × Nat)}
    (tr : Trace (before ++ (i,v)::after) m) (hi : i < 180)
    (fresh : ∀ a ∈ before, a.1 ≠ i) : Write m i v := by
  induction before generalizing m with
  | nil =>
    cases tr with
    | step _ post _ => exact ⟨m,post,rfl,rfl,rfl⟩
  | cons a rest ih =>
    rcases a with ⟨k,w⟩
    cases tr with
    | step tail _ other =>
      have ne : k ≠ i := fresh _ List.mem_cons_self
      exact (ih tail (fun b hb => fresh b (List.mem_cons_of_mem _ hb))).preserve
        (other i hi ne.symm)

def Final (xs : List (Nat × Nat)) (i v : Nat) : Prop :=
  ∃ before after, xs = before ++ (i,v)::after ∧ ∀ a ∈ before, a.1 ≠ i

theorem Trace.writers {k : Fin 4} {sig : Sig2752 k} (tr : Trace xs m)
    (cover : ∀ i < 180, Final xs i ((fields sig).getD i 0)) : Writers m sig := by
  have atSlot (i : Nat) (hi : i < 180) : Written m sig i := by
    obtain ⟨before,after,eq,fresh⟩ := cover i hi
    rw [eq] at tr
    exact tr.latest hi fresh
  exact ⟨atSlot 0 (by decide),atSlot 1 (by decide),fun i _ h => atSlot i (by omega),
    fun i _ h => atSlot i (by omega),fun i _ h => atSlot i (by omega),
    fun i _ h => atSlot i (by omega),fun j _ => atSlot (179-j) (by omega)⟩

#print axioms Trace.latest
#print axioms Trace.writers
end Alias29.U2752.SignerLog.Reader
