import ChainDigitRun
import VerificationChainCounts
import VerificationChainSim

/-! Use the concrete verifier routine for one ordinary digit of
`VerificationChainCounts.Decoded`. Caller costs remain explicit.
An absorbing digit needs a different packet with additional nodes. -/

namespace Alias29.U2752.ChainDigit
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open VerifyChains VerifyStages
open Uniform2752.CountScreen (layer newNX unrank)
set_option autoImplicit false

variable {im : Image} {o s : MachineState} {base : Word} {p : Address} {st n : Nat} {x : Node}
  {A B : Boundary} {before after : Nat}

/-- The whole-digit interface charges at most 26 fixed cycles in
the body. Widen the exact 22-cycle bound without spending the four
cycles of slack on caller instructions. The caller supplies both
ordinary traces and its own fee. -/
theorem call {b k fee : Nat} {Y : Type} {save : Node → Y} {next : Y → MachineState → Prop}
    (hc : CodeAt im o.pc code) (args : Args o p st n x) (bound : st + n < 128)
    (before : Steps im s k b o) (fit : b ≤ fee)
    (after : ∀ t y, Output o y t → ∃ l a v, Steps im t l a v ∧ b + a ≤ fee ∧ next (save y) v) :
    Whole.Call im s (ideal p st n x) save next n fee := by
  refine ⟨o, k, b, _, before, fit, (run hc rfl args bound).conseq (by omega)
    (fun _ _ _ h _ => h), ?_⟩
  rintro t y c ⟨out, rfl⟩ _
  exact ⟨by simp, rfl, rfl, after _ _ out⟩

theorem round (hc : CodeAt im base code) (hs : Inv o base p st (n+1) x s)
    (bound : st + (n+1) < 128) :
    Segment im (fun t => ∃ y, Inv o base p (st+1) n y t) s 1 21 := by
  obtain ⟨first, op, valid, query⟩ := prepare hc hs bound
  have hu := ready_state hs
  let u := ready s base
  have tail : Segment im (fun t => ∃ y, Inv o base p (st+1) n y t) u
      ((hashInput u).blocks + 0) 15 := by
    refine .hash op hu.mode valid ?_
    intro a
    obtain ⟨v, last, hv⟩ := reduce hc rfl hu (by omega) a
    exact .steps last (.next ⟨advance a, hv⟩)
  unfold u at tail
  rw [query] at tail
  exact .steps first tail

/-- A caller may stop before or after the digit. At entry it must
establish the actual code and argument registers. `atCall` can record
any additional facts it needs about the entry state on return. -/
structure Caller (im : Image) (p : Address) (st n before after : Nat) (A B : Boundary) where
  atCall : MachineState → Node → Prop
  setup : ∀ s, A s → Segment im (fun o => ∃ x, atCall o x) s 0 before
  args : ∀ o x, atCall o x → CodeAt im o.pc code ∧ Args o p st n x
  finish : ∀ o x t y, atCall o x → Output o y t → Segment im B t 0 after

def charges (before after : Nat) : Charges := ⟨before + 17, 21, 5 + after⟩

/-- Supply the quantified single-round evidence expected by `Chain`.
The invariant relates the next step in x13 to the remaining count in
x16. There is no requirement to traverse the body for a zero digit. -/
def chain (bound : st + n < 128) (site : Caller im p st n before after A B) :
    Chain im (charges before after) st n A B where
  inv k t := ∃ o x y, site.atCall o x ∧ Inv o o.pc p k (st+n-k) y t
  enter s hs := by
    refine (site.setup s hs).bind (b' := 0) (o' := 17) ?_
    rintro o ⟨x, hx⟩
    obtain ⟨hc, args⟩ := site.args o x hx
    obtain ⟨u, first, hu⟩ := enter hc rfl args (by omega)
    exact .steps first (.next ⟨o, x, x, hx, by rwa [show st+n-st = n by omega]⟩)
  round j s hs := by
    obtain ⟨o, x, y, hx, hy⟩ := hs
    let left := st+n-(st+j.val+1)
    rw [show st+n-(st+j.val) = left+1 by unfold left; omega] at hy
    have path := round (site.args o x hx).1 hy (by unfold left; omega)
    refine path.bind (b' := 0) (o' := 0) ?_
    rintro t ⟨z, hz⟩
    exact .next ⟨o, x, z, hx, hz⟩
  leave s hs := by
    obtain ⟨o, x, y, hx, hy⟩ := hs
    rw [Nat.sub_self] at hy
    obtain ⟨t, last, out⟩ := leave (site.args o x hx).1 hy
    exact .steps last (site.finish o x t y hx out)

/-- Apply the routine only to the ordinary prefix of an in-range
decoded rank. Its start and length use the width at that position,
including the first (clipped) digit of HT3. Neither a search-list
bound nor a signing screen is assumed. -/
def decoded {i : Fin 4} {r : Nat} (hr : r < newNX i.val) (tree leaf : Nat)
    (j : Fin (layer i.val).plain)
    (site : let w := layer i.val
            let d := unrank w r
            Caller im ⟨i.val, tree, leaf, j.val⟩ (w.start d (j.castAdd 9)) (d (j.castAdd 9))
              before after A B) :
    let w := layer i.val
    let d := unrank w r
    Chain im (charges before after) (w.start d (j.castAdd 9)) (d (j.castAdd 9)) A B :=
  chain (endpoint hr (j.castAdd 9)).2 site

#print axioms call
#print axioms round
#print axioms chain
#print axioms decoded
end Alias29.U2752.ChainDigit
