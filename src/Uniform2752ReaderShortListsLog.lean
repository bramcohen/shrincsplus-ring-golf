import Uniform2752MaskRows

/-! ReaderShortListsLog2752 §2. The open nondraw inputs are the
duplicate, shortage and overflow flags, the two ordered child lists
and the first root matches with their distinctness proofs. The
capped sign routine must supply these outputs on nondraw cells alone.
The packed embedding and the disabled row are constructed here. -/
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Uniform2752.CountScreen (data newCT)
open Uniform2753.CountScreen.Rates (loss)
open ShrincsGolfCandidate.Match (pr)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev Tip := Fin (2^128)

def packPair : (Tip × Tip) ↪ Fin (2^256) where
  toFun p := ⟨p.1.val + 2^128 * p.2.val, by omega⟩
  inj' := by
    intro p q h
    have e := congrArg Fin.val h
    change p.1.val + 2^128 * p.2.val = q.1.val + 2^128 * q.2.val at e
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- The old root-child prefixes, before any padding for the bucket bound. -/
def oldChild : ℕ → ℕ
  | 0 => 9667
  | 1 => 10611
  | 2 => 9270
  | _ => 10988

structure Roots (l : ℕ) where
  left : Fin (oldChild l) ↪ Tip
  right : Fin (oldChild l) ↪ Tip
  matchesAt : Fin (data l).offers ↪ (Fin (oldChild l) × Fin (oldChild l))

def Roots.encode {l : ℕ} (r : Roots l) : Fin (data l).offers ↪ Fin (2^256) :=
  r.matchesAt.trans ((Function.Embedding.prodMap r.left r.right).trans packPair)

structure Nondraw (l : ℕ) (N : Type) where
  duplicate : (N → Ans) → Prop
  shortage : (N → Ans) → Prop
  overflow : (N → Ans) → Prop
  roots : ∀ p, ¬ (duplicate p ∨ shortage p ∨ overflow p) → Roots l

variable {l : ℕ} {J : Type} [Fintype J] [DecidableEq J] {sp : DrawSplit J}

def Nondraw.short {N : Type} (n : Nondraw l N) (p : N → Ans) :=
  n.duplicate p ∨ n.shortage p ∨ n.overflow p

def failsOn (sp : DrawSplit J) (n : Nondraw l sp.N) (v : J → Ans) :=
  n.short (sp.equiv v).1

structure Lists (l : ℕ) (sp : DrawSplit J) where
  carry : Fin (newCT l)
  short : (sp.N → Ans) → Prop
  pairs : ∀ p, ¬ short p → (Fin (data l).offers ↪ Fin (2^256))
  bound : pr (fun v => short (sp.equiv v).1) ≤ (loss l : ℝ)

def active (c : Fin (newCT l)) (n : Nondraw l sp.N)
    (h : pr (failsOn sp n) ≤ (loss l : ℝ)) : Lists l sp where
  carry := c
  short := n.short
  pairs p ok := (n.roots p ok).encode
  bound := h

def inactive (c : Fin (newCT l)) (sp : DrawSplit J) (hl : l < 4) : Lists l sp where
  carry := c
  short _ := False
  pairs _ _ := Fin.castLEEmb (offers_lt l).le
  bound := by
    rcases l with _ | _ | _ | _ | l <;> first | omega | norm_num [pr, loss]

end
end Uniform2752.Reuse.Mask.LogRows
