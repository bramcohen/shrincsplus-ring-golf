import Uniform2754LightRankSkip
import Uniform2754LightRootClip

/-! UNTESTED. A recursive closed chain of stage states. `rankSkipOf s m W` is the skipped fee bank of stage `m` over the
streamed sample of any occupancy `W`; `chain s n` starts at `clip s.late (rank0Fast s)` (stage one) and steps with
`clip s.late (rankSkipOf s (n+1) (chain s n))`. `state_succ_chain : s.state (n+1) = chain s n` ties it to the setup, so
`scanChain s m` (guards over the chain) gives `scanChain_test : s.test (n+1) = true` for `n < m`. The chain never refers to
`s.rank` or `s.state` past the root, which is what a kernel run needs. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

def rankSkipOf (s : Setup) (m : Nat) (W : Occupancy) : Bank := fun l i g F G =>
  Packet.fee l (skipDot (Sparse.sample W s.q (Setup.age s.u m).1 (Setup.age s.u m).2)
    l i g F G (pairs (s.stage m) l))

def chain (s : Setup) : Nat → Occupancy
  | 0 => clip s.late (rank0Fast s)
  | n+1 => clip s.late (rankSkipOf s (n+1) (chain s n))

theorem state_succ_chain (s : Setup) (n : Nat) : s.state (n+1) = chain s n := by
  induction n with
  | zero => exact state_one_fast s
  | succ n ih =>
    rw [state_succ_succ_skip s n]
    show clip s.late (rankSkipOf s (n+1) (s.state (n+1))) = clip s.late (rankSkipOf s (n+1) (chain s n))
    rw [ih]

def scanChain (s : Setup) (m : Nat) : Bool :=
  (List.range m).all fun n => squareSkipN s (n+1) (chain s n)

theorem scanChain_test (s : Setup) (m : Nat) (h : scanChain s m = true) (n : Nat) (hn : n < m) :
    s.test (n+1) = true := by
  have h1 := (List.all_eq_true.mp h) n (List.mem_range.mpr hn)
  apply squareSkipN_test s n
  rw [state_succ_chain s n]
  exact h1

theorem scanChain_all (s : Setup) (m : Nat) (h0 : rootClosed s = true) (h : scanChain s m = true)
    (n : Nat) (hn : n ≤ m) : s.test n = true := by
  cases n with
  | zero => exact rootClosed_test s h0
  | succ n => exact scanChain_test s m h n (by omega)

#print axioms state_succ_chain
#print axioms scanChain_test
#print axioms scanChain_all
end WarmCore.Intake.Light.Stream
