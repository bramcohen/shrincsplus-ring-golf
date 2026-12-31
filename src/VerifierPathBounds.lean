import VerifierPathGroups
namespace Alias29.U2752.Verifier.PathBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Wire (pathMod)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
def bound (k : Fin 4) (i : Fin 36) : ℕ → ℕ
 | 0 => 0
 | n+1 => Sibling.cycles (pathMod k i) + 9 + 40 + bound k (i+1) n
theorem cost_le (dir : Word) : Order.cost dir ≤ 9 := by
 unfold Order.cost
 split <;> decide
theorem budget_le (k : Fin 4) (i : Fin 36) (dir : Word) (n : ℕ) :
  Parent.budget k i dir n ≤ bound k i n := by
 induction n generalizing i dir with
 | zero => exact le_rfl
 | succ n ih =>
   rw [Parent.budget, bound]
   exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (cost_le dir) _) _) (ih _ _)
def tailCost (k g : Fin 4) :=
 Sibling.cycles (pathMod k (handoff k g)) + 9 + (if g = 0 then 3 else 6)
def ordinary (k : Fin 4) (g : Fin 5) :=
 bound k (start k g) (repeats k g) +
  if h : g.val < 4 then tailCost k ⟨g.val,h⟩ else 201
def blocks (k : Fin 4) (g : Fin 5) := repeats k g + (if g = 4 then 3 else 0)
theorem lower : ∀ k g : Fin 4,
 ordinary k g.castSucc = bound k (start k g.castSucc) (repeats k g.castSucc) +
  tailCost k g ∧ blocks k g.castSucc = repeats k g.castSucc := by decide +kernel
variable {k : Fin 4} {sig : Wire.Sig2752 k} {s t : MachineState}
def Draw (sig : Wire.Sig2752 k) (g : Fin 4) (s : MachineState) :=
 Parent.Drawn s sig (start k g.castSucc) (repeats k g.castSucc) (handoff k g) g.val
theorem Draw.cursor_eq {g : Fin 4} (d : Draw sig g s t) :
  t.getReg .x24 = cursor k g.succ ∧ Parent.Loaded t sig := by
 obtain ⟨_, _, _, ptr, tab, _⟩ := Parent.Drawn.frame d
 rw [advance] at ptr
 exact ⟨ptr, tab⟩
theorem layer_bound (l : Fin 3) (r : Parent.Ready s sig (start k l.succ.castSucc)
  (repeats k l.succ.castSucc)) (pc : s.pc = 11264)
  (layer : (s.getReg .x23).toNat = l.val) (control : s.getReg .x4 = Order.row l.val) :
  Segment image (Draw sig l.succ s) s (blocks k l.succ.castSucc) (ordinary k l.succ.castSucc) := by
 rw [(lower k l.succ).1, (lower k l.succ).2]
 refine (r.next_draw pc (j := handoff k l.succ) rfl l layer control).weaken le_rfl ?_
 apply Nat.add_le_add (budget_le _ _ _ _)
 unfold Parent.finalCost tailCost
 rw [if_neg (Fin.succ_ne_zero l)]
 have := cost_le (s.getReg .x22 >>> (rest k l.succ.castSucc + 1))
 omega
theorem top_bound (r : Parent.Ready s sig (start k 4) (repeats k 4))
  (pc : s.pc = 11264) (layer : s.getReg .x23 = 3)
  {q : Last.Field139} {m : Uniform2752.Digest.Token} {pk : PublicKey}
  (field : Last.wide (s.getMem 12608) (s.getMem 12616) = q.val)
  (mark : (s.getMem 4384).toNat = m.val) (key : KeyExit.Stored s pk) :
  Segment image (fun _ => False) s (blocks k 4) (ordinary k 4) :=
 (r.terminal pc layer field mark key).weaken le_rfl
  (Nat.add_le_add_right (budget_le _ _ _ _) 201)
#print axioms budget_le
#print axioms Draw.cursor_eq
#print axioms layer_bound
#print axioms top_bound
end Alias29.U2752.Verifier.PathBudget
