import ReaderOwnerHalfRead2752

/-! ReaderPhysicalReplay2752.md, recover every degree from a retained fill. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.MenuChain (Triple walk absorb pairTag serial zero load spec)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

structure Fill where
  header : Word
  base : Nat
  nonce : Nat
  left : Triple
  right : Triple

namespace Fill
variable (q : Hash) (H : Word) (B d r : Nat) (x : Triple)

theorem walk_zero : (walk q H B 0 r x).2 = (walk q H B d r x).1 := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    simp only [walk,if_neg (show 0 ≠ r+1 by omega)]
    exact ih _

theorem walk_top : (walk q H B r r x).2 = x := by
  cases r with
  | zero => rfl
  | succ r => simp only [walk,if_true]

theorem walk_next (lt : d < r) :
    (walk q H B d r x).2 = absorb q H (serial B d) (walk q H B (d+1) r x).2 zero := by
  induction r generalizing x with
  | zero => omega
  | succ r ih =>
    by_cases eq : d = r
    · subst d
      rw [walk_top]
      simp only [walk,if_neg (show r ≠ r+1 by omega)]
      exact walk_top q H B r _
    · simp only [walk,if_neg (show d ≠ r+1 by omega),if_neg (show d+1 ≠ r+1 by omega)]
      exact ih _ (by omega)

variable (f : Fill)

def start := absorb q f.header (pairTag f.base f.nonce) f.left f.right

def node (e : Nat) := (walk q f.header f.base e 7 (f.start q)).2

def label (e : Nat) : Fin (2^129) :=
  let a := f.node q e
  ((a.hi.extractLsb' 0 1 ++ a.mid) ++ a.lo).toFin

def input (e : Nat) : Query :=
  if e = 7 then Signer.MenuChain.query f.header (pairTag f.base f.nonce) f.left f.right
  else Signer.MenuChain.query f.header (serial f.base e) (f.node q (e+1)) zero

theorem node_top : f.node q 7 = f.start q := walk_top q _ _ _ _

theorem node_next {e : Nat} (lt : e < 7) :
    f.node q e = absorb q f.header (serial f.base e) (f.node q (e+1)) zero :=
  walk_next q _ _ _ _ _ lt

theorem node_eq (g : Hash) (same : ∀ i, i ≤ 7 → q (f.input q i) = g (f.input q i))
    (e : Nat) (he : e ≤ 7) : f.node q e = f.node g e := by
  suffices aux : ∀ n i : Nat, i+n = 7 → f.node q i = f.node g i from aux (7-e) e (by omega)
  intro n
  induction n with
  | zero =>
    intro i hi
    have : i = 7 := by omega
    subst i
    have h := same 7 le_rfl
    rw [input,if_pos rfl] at h
    rw [node_top,node_top,start,start,absorb,absorb,h]
  | succ n ih =>
    intro i hi
    have lt : i < 7 := by omega
    have h := same i (by omega)
    rw [input,if_neg (Nat.ne_of_lt lt)] at h
    rw [node_next q f lt,node_next g f lt,← ih (i+1) (by omega),absorb,absorb,h]

theorem stored {s : MachineState} {ptr : Word}
    (h : Loaded q f.header f.base d f.nonce s ptr f.left f.right) :
    load s ptr = f.node q 0 ∧ load s (ptr+24) = f.node q d := by
  obtain ⟨a,l,r,u,v⟩ := h
  simp only [spec,l,r] at u v
  exact ⟨u.trans (walk_zero q f.header f.base d 7 (f.start q)).symm,v⟩

#print axioms walk_zero
#print axioms walk_top
#print axioms walk_next
#print axioms node_top
#print axioms node_next
#print axioms node_eq
#print axioms stored
end Fill
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
