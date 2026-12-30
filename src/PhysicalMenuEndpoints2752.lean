import MenuChainSpec2752

/-! PhysicalMenu2752.md, Machine endpoint and grid interfaces. -/
namespace Alias29.U2752.Signer.MenuChain.Replay
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Wire
set_option autoImplicit false

def Follows (q : Hash) (s : MachineState) (hdr : Word) (base nonce : ℕ)
    (L : ℕ → Triple) : Prop :=
  absorb q hdr (pairTag base nonce) (load s (s.getReg .x6))
    (load s (s.getReg .x7)) = L 7 ∧
  ∀ n < 7, absorb q hdr (serial base n) (L (n+1)) zero = L n

variable {q : Hash} {s t : MachineState} {hdr dest : Word} {base nonce d : ℕ}
  {L : ℕ → Triple}

theorem walk_labels (h : Follows q s hdr base nonce L) (n : ℕ) (hn : n ≤ 7) :
    (walk q hdr base d n (L n)).1 = L 0 ∧
    (d ≤ n → (walk q hdr base d n (L n)).2 = L d) := by
  induction n with
  | zero =>
    refine ⟨rfl,fun hd => ?_⟩
    have e : d = 0 := by omega
    subst d
    rfl
  | succ n ih =>
    obtain ⟨root,mark⟩ := ih (Nat.le_of_succ_le hn)
    simp only [walk,h.2 n hn]
    refine ⟨root,fun hd => ?_⟩
    split
    next e => rw [e]
    next e => exact mark (Nat.le_of_lt (lt_of_le_of_ne hd e))

theorem installed (h : Follows q s hdr base nonce L) (hd : d ≤ 7)
    (done : Done s t hdr dest (spec q s hdr base d nonce)) :
    load t dest = L 0 ∧ load t (dest+24) = L d := by
  rw [done.root,done.mark,spec,h.1]
  have facts := walk_labels (d := d) h 7 le_rfl
  exact ⟨facts.1,facts.2 hd⟩

structure Endpoints (s t : MachineState) (addr : Word) (slot : ℕ)
    (S T : ℕ → Triple) : Prop where
  leftRoot : load s addr = S 0
  rightRoot : load t addr = T 0
  halfZero : 20 ≤ slot → S 0 = T 0

theorem Endpoints.half {slot : ℕ} {S T : ℕ → Triple}
    (h : Endpoints s t dest slot S T) (hi : 20 ≤ slot) :
    load t dest = load s dest :=
  h.rightRoot.trans ((h.halfZero hi).symm.trans h.leftRoot.symm)

#print axioms walk_labels
#print axioms installed
#print axioms Endpoints.half
end Alias29.U2752.Signer.MenuChain.Replay
