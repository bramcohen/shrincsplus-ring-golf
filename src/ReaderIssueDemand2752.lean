import Uniform2752JoinState
import SignLogCapFreshDraw2752

/-! One demand in the capped lazy traversal. The local windows supply
one descent, one scan or one leaf. No join window assumes a child run.
The node type can include the ancestor stack and the fixed reference.
The postcondition is relative to the original entry, so advancing an
empty half-step cannot silently change the required frame. -/
namespace Alias29.U2752.ReaderDemand
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.JoinReuse Uniform2752.JoinCursor
open LogHeads.FreshDraw
open TopSeek (loc Kept)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

structure Model (N : Type) where
  run : MachineState → MachineState → ℕ → Prop
  trans : ∀ {s t u i j}, run s t i → run t u j → run s u (i+j)
  height : N → ℕ
  cap : N → ℕ
  seek : N → ℕ → MachineState → Prop
  post : N → ℕ → MachineState → MachineState → Prop

variable {N : Type} (M : Model N)

def Supply (n : N) (r : ℕ) (s : MachineState) : Prop :=
  ∃ u k, M.run s u k ∧ M.post n r s u

/-- Physical row predicates are chosen once for this invocation.
They can carry all waiting records and the current cache. -/
structure Rows where
  m : ℕ
  test : Pair → Bool
  out : List Pair
  idle : ℕ → MachineState → Prop
  scan : ℕ → List Pair → MachineState → Prop

variable (n : N) (r : ℕ) (s : MachineState) (R : Rows)

def AtRow (a : ℕ) (t : MachineState) : Prop :=
  (R.idle a t ∧ Inv R.test R.m R.m (M.cap n) a R.out []) ∨
    ∃ q, R.scan a q t ∧ Inv R.test R.m R.m (M.cap n) (a+1) R.out q

/-- A resumed row already includes its delivered child. A fresh row
has a continuation for any valid return from the smaller subtree. -/
structure Windows : Prop where
  count : R.out.length = r
  enough : M.cap n ≤ (first R.test R.m R.m (M.cap n)).length
  enter : ∃ a t k, M.run s t k ∧ AtRow M n R a t
  descend : ∀ a t, R.idle a t → a < R.m + R.m → a/2 < R.m →
    ∃ child v i, M.height child < M.height n ∧ M.cap child = R.m ∧
      M.run t v i ∧ M.seek child (a/2) v ∧
      ∀ u, M.post child (a/2) v u →
        ∃ w j, M.run u w j ∧ R.scan a (step R.test R.m R.m a) w
  advance : ∀ a t, R.scan a [] t →
    ∃ u k, M.run t u k ∧ R.idle (a+1) u
  deliver : ∀ a p q t, R.scan a (p::q) t →
    Inv R.test R.m R.m (M.cap n) (a+1) (R.out ++ [p]) q →
    R.out ++ [p] = (first R.test R.m R.m (M.cap n)).take (r+1) →
    ∃ u k, M.run t u k ∧ M.post n r s u

structure Local : Prop where
  tip : ∀ n r s, M.height n = 0 → r < M.cap n → M.seek n r s → Supply M n r s
  join : ∀ n r s, 0 < M.height n → r < M.cap n → M.seek n r s →
    ∃ R, Windows M n r s R

variable {M n r s R}

theorem productive (W : Windows M n r s R) (room : r < M.cap n)
    {a : ℕ} (I : Inv R.test R.m R.m (M.cap n) a R.out []) :
    a < R.m + R.m := by
  have lim := I.limit
  by_contra bad
  have e := finish I (Or.inr ⟨by omega,rfl⟩)
  have len := W.count
  rw [e] at len
  have := W.enough
  omega

/-- Expose the pending suffix before decreasing the row budget.
An empty suffix is possible on both a fresh and a resumed row. -/
theorem prepare (W : Windows M n r s R) (room : r < M.cap n)
    (smaller : ∀ c j v, M.height c < M.height n → j < M.cap c →
      M.seek c j v → Supply M c j v)
    {a : ℕ} {t : MachineState} (atRow : AtRow M n R a t) :
    ∃ q u k, (t = u ∨ M.run t u k) ∧ R.scan a q u ∧
      Inv R.test R.m R.m (M.cap n) (a+1) R.out q := by
  rcases atRow with ⟨idle,I⟩ | ⟨q,scan,I⟩
  · have more := productive W room I
    have small : a/2 < R.m := by omega
    obtain ⟨c,v,i,lt,cap,down,start,back⟩ := W.descend a t idle more small
    obtain ⟨u,k,run,done⟩ := smaller c (a/2) v lt (by omega) start
    obtain ⟨w,j,up,scan⟩ := back u done
    exact ⟨_,w,_,Or.inr (M.trans (M.trans down run) up),scan,draw I more⟩
  · exact ⟨q,t,0,Or.inl rfl,scan,I⟩

theorem rows_supply (W : Windows M n r s R) (room : r < M.cap n)
    (smaller : ∀ c j v, M.height c < M.height n → j < M.cap c →
      M.seek c j v → Supply M c j v)
    (fuel : ℕ) {a : ℕ} {t : MachineState} {i : ℕ}
    (left : R.m + R.m - a ≤ fuel) (path : M.run s t i)
    (atRow : AtRow M n R a t) : Supply M n r s := by
  induction fuel using Nat.strong_induction_on generalizing a t i with
  | h fuel ih =>
    obtain ⟨q,u,k,link,scan,I⟩ := prepare W room smaller atRow
    have prefixRun : ∃ j, M.run s u j := by
      rcases link with eq | seg
      · exact ⟨i,eq ▸ path⟩
      · exact ⟨_,M.trans path seg⟩
    obtain ⟨j,pre⟩ := prefixRun
    cases q with
    | nil =>
      have lim := I.limit
      obtain ⟨v,b,move,idle⟩ := W.advance a u scan
      exact ih (R.m + R.m - (a+1)) (by omega) (a := a+1)
        (Nat.le_refl _) (M.trans pre move) (Or.inl ⟨idle,I⟩)
    | cons p q =>
      have cnt := W.count
      have emitted := emit I (by omega)
      have eq := resume emitted
      rw [List.length_append, List.length_singleton, cnt] at eq
      obtain ⟨v,b,run,post⟩ := W.deliver a p q u scan emitted eq
      exact ⟨v,_,M.trans pre run,post⟩

theorem supply (L : Local M) (room : r < M.cap n) (start : M.seek n r s) :
    Supply M n r s := by
  suffices aux : ∀ h, ∀ c j v, M.height c = h → j < M.cap c →
      M.seek c j v → Supply M c j v from aux _ n r s rfl room start
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro c j v height small entry
    by_cases leaf : M.height c = 0
    · exact L.tip c j v leaf small entry
    obtain ⟨B,W⟩ := L.join c j v (by omega) small entry
    obtain ⟨a,t,k,path,row⟩ := W.enter
    exact rows_supply W small (fun d l u lt =>
      ih (M.height d) (lt.trans_le height.le) d l u rfl) _ (Nat.le_refl _) path row

/-- At a nonroot entry, reconstruct the two cases from the physical
cursor. The live case allows n = 0 at a one-past pointer. -/
theorem enter_frame {a cur p : ℕ} {t : MachineState}
    (frame : Uniform2752.JoinState.Frame R.test R.m R.m (M.cap n) a cur p R.out)
    (fresh : cur = 0 → R.idle a t)
    (live : cur ≠ 0 → ∀ k j, cur = p + 32*k →
      k+j = Uniform2752.JoinPartner.width R.m R.m a →
      R.scan a (Uniform2752.JoinPartner.pending R.test a k j) t) :
    AtRow M n R a t := by
  by_cases zero : cur = 0
  · subst cur
    exact Or.inl ⟨fresh rfl,frame.fresh⟩
  · obtain ⟨k,j,eq,len,I⟩ := frame.live zero
    exact Or.inr ⟨_,live zero k j eq len,I⟩

/-- Adapter with precisely the childSubtree conclusion of fresh_draw_cycle.
The launch and projection concern only the local representation. -/
theorem childSubtree (L : Local M) {base rootAddr : Word} {a : ℕ}
    {peerProtected : Word → Prop}
    (room : a/2 < M.cap n)
    (launch : ∀ t : MachineState, t.pc = base →
      t.getReg .x4 = drawChild rootAddr a → Kept s t → M.seek n (a/2) t)
    (project : ∀ t u, M.post n (a/2) t u →
      u.pc = loc base 18 ∧ u.getReg .x4 = drawChild rootAddr a ∧
      DescendantFrozen rootAddr a peerProtected t u) :
    ∀ t : MachineState, t.pc = base → t.getReg .x4 = drawChild rootAddr a → Kept s t →
      ∃ u k, M.run t u k ∧ u.pc = loc base 18 ∧
        u.getReg .x4 = drawChild rootAddr a ∧
        DescendantFrozen rootAddr a peerProtected t u := by
  intro t pc reg keep
  obtain ⟨u,k,run,post⟩ := supply L room (launch t pc reg keep)
  exact ⟨u,k,run,project t u post⟩

#print axioms productive
#print axioms prepare
#print axioms rows_supply
#print axioms supply
#print axioms enter_frame
#print axioms childSubtree
end Alias29.U2752.ReaderDemand
