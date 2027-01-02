import VerifierPathGroups

/-! Direction-independent bounds from each repeating-reader entry
through the next draw or through HALT. Include final handoff records
and all layer-control instructions following the repeating loop. -/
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

def column (f : Fin 4 → Fin 5 → ℕ) (k : Fin 4) := (List.finRange 5).map (f k)

/-- In order from the owner through HT3, the two short paths move
one masked edge each to the owner. Total costs stay fixed. -/
theorem table : ∀ k : Fin 4,
    let a := (col k).val
    let b := (row k).val
    column (fun k g => (start k g).val) k = [0,4+a+b,12+a+b,21+b,29+b] ∧
    column repeats k = [3+a+b,7,8-a,7,7-b] ∧
    column ordinary k = [255+73*(a+b),617,824-73*a,684,779-73*b] ∧
    column blocks k = [3+a+b,7,8-a,7,10-b] := by decide +kernel

theorem totals : ∀ k : Fin 4,
    (column ordinary k).sum = 3159 ∧ (column blocks k).sum = 35 ∧
    (column ordinary k).sum + ORACLE_QUERY_RISCV_CYCLES * (column blocks k).sum = 7709 := by
  decide +kernel

variable {k : Fin 4} {sig : Wire.Sig2752 k} {s t : MachineState}

/-- The last record for group g determines the pointer at draw g. -/
def Draw (sig : Wire.Sig2752 k) (g : Fin 4) (s : MachineState) :=
  Parent.Drawn s sig (start k g.castSucc) (repeats k g.castSucc) (handoff k g) g.val

theorem Draw.cursor_eq {g : Fin 4} (d : Draw sig g s t) :
    t.getReg .x24 = cursor k g.succ ∧ Parent.Loaded t sig := by
  obtain ⟨_, _, _, ptr, tab, _⟩ := Parent.Drawn.frame d
  rw [advance] at ptr
  exact ⟨ptr, tab⟩

theorem owner_bound (r : Parent.Ready s sig (start k 0) (repeats k 0)) (pc : s.pc = 7464) :
    Segment image (Draw sig 0 s) s (blocks k 0) (ordinary k 0) := by
  change Segment image _ s (blocks k (0 : Fin 4).castSucc) (ordinary k (0 : Fin 4).castSucc)
  rw [(lower k 0).1, (lower k 0).2]
  refine (r.owner_draw pc (j := handoff k 0) rfl).weaken le_rfl ?_
  apply Nat.add_le_add (budget_le _ _ _ _)
  change Parent.finalCost k (handoff k 0) _ _ + 3 ≤
    Sibling.cycles (pathMod k (handoff k 0)) + 9 + 3
  unfold Parent.finalCost
  exact Nat.add_le_add_right (Nat.add_le_add_left (cost_le _) _) _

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

end Alias29.U2752.Verifier.PathBudget
