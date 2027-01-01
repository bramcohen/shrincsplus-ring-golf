import ReaderMeasureOwnerNeed2752

/-! Focused owner replay, first-return zero-bit identification, and focused replacement.
See docs/reduction/FocusedOwner2752.md and ReaderNormalizedStart2752.md §2. -/
namespace Uniform2752.Reader.Prep.Measure.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Alias29.Shortage Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert
open Uniform2752.CountScreen (newCT)
open Uniform2752.Reuse.Mask
open Uniform2752.Reuse.Mask.LogRows (Calls ownerCarry)
open Alias29.U2752.SignerLog (sub)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix)
open Alias29.U2752.Signer.Scan.OwnerPath (Height resume)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 2500000
attribute [local irreducible] layoutDeep

variable {D : Finset Query}

def focus (E : P → Query → Prop) (p : P) (z : Row D p) : Row D p := fun j =>
  if E p ((layoutDeep D).leaf.block p j).val then z j else 0

theorem focused (E : P → Query → Prop) (p : P) (z : Row D p) (q : Query) :
    extend p (focus E p z) q = if E p q then extend p z q else 0 := by
  by_cases mem : ∃ j, ((layoutDeep D).leaf.block p j).val = q
  · obtain ⟨j,rfl⟩ := mem
    rw [on_row,on_row]
    rfl
  · rw [extend,dif_neg mem,extend,dif_neg mem]
    split <;> rfl

variable (R : MachineState → ℕ → Prop) (E : P → Query → Prop) (p : P) (s : MachineState)

def localHash (x : D → Ans) : Hash :=
  extend (D := D) p (focus (D := D) E p
    (fun j => x ((layoutDeep D).leaf.block p j)))

def localNeed (x : D → Ans) (d : D) : Prop :=
  (∃ j, (layoutDeep D).leaf.block p j = d) ∧ E p d.val ∧
    touched R (localHash E p x) s d.val

theorem local_retained (x y : D → Ans)
    (agree : ∀ d, localNeed R E p s x d → x d = y d) :
    Retained R (localHash E p x) (localHash E p y) s := by
  intro i live q hq
  by_cases mem : ∃ j, ((layoutDeep D).leaf.block p j).val = q
  · obtain ⟨j,rfl⟩ := mem
    unfold localHash
    rw [on_row,on_row]
    unfold focus
    by_cases he : E p ((layoutDeep D).leaf.block p j).val
    · rw [if_pos he,if_pos he]
      exact agree _ ⟨⟨j,rfl⟩,he,i,live,hq⟩
    · rw [if_neg he,if_neg he]
  · unfold localHash
    rw [extend,dif_neg mem,extend,dif_neg mem]

theorem local_replace (x y : D → Ans)
    (agree : ∀ d, localNeed R E p s x d → x d = y d) :
    (first R (localHash E p x) s ↔ first R (localHash E p y) s) ∧
    localNeed R E p s x = localNeed R E p s y := by
  have keep := local_retained R E p s x y agree
  refine ⟨first_retained R keep,?_⟩
  funext d
  unfold localNeed
  rw [touched_eq R keep]

def zeroExit (st : MachineState) (_ : ℕ) : Prop :=
  (∃ l : Height, st.pc = resume l) ∧ st.getReg .x10 = 0

def TreeExit (t : MachineState) : Prop :=
  (∃ l : Height, t.pc = resume l) ∧ (t.getReg .x10 = 1 ∨ t.getReg .x10 = 0)

theorem at_return {g : Hash} {st t : MachineState} {n : ℕ}
    (pre : Prefix (sub.image .sign) g cut st t n) (out : TreeExit t)
    (uniq : ∀ {t₁ t₂ n₁ n₂}, Prefix (sub.image .sign) g cut st t₁ n₁ → TreeExit t₁ →
      Prefix (sub.image .sign) g cut st t₂ n₂ → TreeExit t₂ → n₁ = n₂ ∧ t₁ = t₂) :
    first zeroExit g st ↔ t.getReg .x10 = 1 := by
  constructor
  · rintro ⟨m,⟨u,l,pm,pc,one⟩,_⟩
    have ⟨_,eq⟩ := uniq pm ⟨⟨l,pc⟩,.inl one⟩ pre out
    rw [← eq]
    exact one
  · intro one
    refine ⟨n,⟨t,out.1.choose,pre,out.1.choose_spec,one⟩,fun j hj => ⟨?_,?_⟩⟩
    · rintro ⟨u,l,pj,pc,uone⟩
      have ⟨en,_⟩ := uniq pj ⟨⟨l,pc⟩,.inl uone⟩ pre out
      omega
    · intro u _ pj ⟨hl,uzero⟩
      have ⟨en,_⟩ := uniq pj ⟨hl,.inr uzero⟩ pre out
      omega

theorem zero_bit_at_return {g : Hash} {st t : MachineState} {n : ℕ}
    (pre : Prefix (sub.image .sign) g cut st t n) (out : TreeExit t)
    (uniq : ∀ {t₁ t₂ n₁ n₂}, Prefix (sub.image .sign) g cut st t₁ n₁ → TreeExit t₁ →
      Prefix (sub.image .sign) g cut st t₂ n₂ → TreeExit t₂ → n₁ = n₂ ∧ t₁ = t₂) :
    ¬ first zeroExit g st ↔ t.getReg .x10 = 0 := by
  rw [at_return pre out uniq]
  rcases out.2 with one | zero
  · rw [one]
    exact ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩
  · rw [zero]
    exact ⟨fun _ => rfl, fun _ h => absurd h (by decide)⟩

def normalizedFocused (entry : P → Fin (newCT 0) → MachineState) (C : Calls D) : Calls D :=
  { C with ownerExitOne := fun q k z => first R (extend q (focus E q z)) (entry q k) }

#print axioms focused
#print axioms local_retained
#print axioms local_replace
#print axioms at_return
#print axioms zero_bit_at_return
end
end Uniform2752.Reader.Prep.Measure.Owner

namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf RiscvZkvm.Rv64 Alias29.Shortage Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert
open Uniform2752.Reuse.Mask
open Uniform2752.Reuse.Mask.LogRows
open Uniform2752.CountScreen (newCT)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 550
attribute [local irreducible] unpackCoefficients layoutDeep

variable {D : Finset Query} (hb : Bank.book ⊆ D) (C : Calls D)
    (R : MachineState → ℕ → Prop) (E : P → Query → Prop)
    (entry : P → Fin (newCT 0) → MachineState)

structure KeptFocused (K : D → Prop) (x : D → Ans) : Prop where
  endpoints : ∀ l n, l < 4 → ∀ i j, K (endpoint hb l n i j)
  ht3 : (C.ht3 (tau hb 3 0 x)).Kept (fun j => j.val) K x
  ht2 : ∀ a, (top hb C).kept hb C.ht2 a K x
  ht1 : ∀ a, (suffix hb C).kept hb C.ht1 a K x
  ht0 : ∀ a, (branch hb C).kept hb C.ht0 a K x
  letters : ∀ p, clearAt hb C p x → ∀ d,
    Owner.localNeed R E p (entry p (ownerCarry hb C p x)) x d → K d

theorem KeptFocused.replace {K : D → Prop} {x y : D → Ans}
    (kept : KeptFocused hb C R E entry K x) (same : ∀ d, K d → x d = y d) :
    Replacement hb (Owner.normalizedFocused R E entry C) x y := by
  refine ⟨?_,kept.ht3.together same,fun a => (top hb C).of_kept hb C.ht2 a (kept.ht2 a) same,
    fun a => (suffix hb C).of_kept hb C.ht1 a (kept.ht1 a) same,
    fun a => (branch hb C).of_kept hb C.ht0 a (kept.ht0 a) same,?_⟩
  · intro l n hl
    unfold tau
    funext i j
    rw [same _ (kept.endpoints l n hl i j)]
  · intro p on
    exact (Owner.local_replace R E p (entry p (ownerCarry hb C p x)) x y
      (fun d hd => same d (kept.letters p on d hd))).1

#print axioms KeptFocused.replace
end
end Uniform2752.Reader.Prep.Measure
