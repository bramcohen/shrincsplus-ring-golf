import SignLogReaderPlaced2752
import SignLogReaderRetained2752

/-! Retain only places picked through the winning site of this sign.
See docs/reduction/RetainedSuppliers2752.md, section 1. -/
namespace Alias29.U2752.SignerLog.Reader.CapReplay
open ShrincsGolf OracleComp OracleSpec RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Uniform2752.Digest (Mark Place pick)
open Uniform2752.Loop (History)
open Uniform2752.GiveUp.Phys
open Uniform2752.SignRows (Stages)
open Uniform2752.PhysSelect (addrEq)
open Uniform2754.Calls.Digest (Stage)
open Short2755.Primary.RootGame.Alias29.External.Projection
  (msg Dig Starts DigTab FibTab)
open _root_.Alias29.Digest (Answer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000
attribute [local irreducible] msg

def prefixKeep (mark : Mark) (m : Message) (base : Salt) (h : Hash)
    (i : Nat) (K : Place → Bool) (q : Place) : Bool :=
  if ∃ u ≤ i, pick mark (raw m base h u) = some q then K q else false

variable {O Out : Type} {S : Salt → BitVec 256 → Stages O Out}
  {visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
  {mark : Mark} {m : Message} {base : Salt} {h : Hash}
  {i j : Nat} {fs : History Place} {p : Place} {out : Out} {K : Place → Bool}
  {D : Finset Query} {st : MachineState} {C : Set D} {R : Nat → Place → Set D}

/-- Both paid failures and skipped picks are excluded by the logged addresses. -/
theorem Prefix.offBefore (pre : Prefix mark visit m base h i j fs)
    (off : ∀ f ∈ fs, ∀ q, addrEq f.2 q f.1 → K q = false)
    {u : Nat} (lt : u < i) {q : Place} (sel : pick mark (raw m base h u) = some q) :
    K q = false := by
  rcases pre.past u lt q sel with ⟨s, _, mem⟩ | ⟨_, _, v, s, _, _, mem, same⟩
  · exact off (q,s) mem q (by change addrEq s q q; cases s <;> rfl)
  · exact off (v,s) mem q same

theorem Success.retainedPrefix (win : Success mark visit m base h out i j fs p)
    (rf : ReplayFacts st visit S C R) (active : K p = true)
    (off : ∀ f ∈ fs, ∀ q, addrEq f.2 q f.1 → K q = false) :
    Retained S visit mark m base h i p (prefixKeep mark m base h i K) := by
  have last := (selectPhys_some win.selected).1
  have kept : ∀ q, prefixKeep mark m base h i K q = true →
      K q = true ∧ ∃ u ≤ i, pick mark (raw m base h u) = some q := by
    intro q ok
    unfold prefixKeep at ok
    split at ok
    · rename_i witness
      exact ⟨ok, witness⟩
    · cases ok
  constructor
  · rw [prefixKeep, if_pos ⟨i, le_rfl, last⟩]
    exact active
  · intro q ok
    obtain ⟨yes, u, le, sel⟩ := kept q ok
    rcases lt_or_eq_of_le le with lt | rfl
    · cases yes.symm.trans (win.pre.offBefore off lt sel)
    · have eq := Option.some.inj (sel.symm.trans last)
      subst q
      have ret := win.returned
      rw [result, rf.compose, Stages.compose_eval] at ret
      exact ⟨_, _, out, ret⟩
  · intro u lt q sel ok
    cases (kept q ok).1.symm.trans (win.pre.offBefore off lt sel)

/-- Restriction does not change any decoded option on the installed prefix. -/
theorem decoded_prefixKeep (answer : BitVec 256 → Answer) {u : Nat} (le : u ≤ i) :
    decoded mark (prefixKeep mark m base h i K) answer (raw m base h u) =
      decoded mark K answer (raw m base h u) := by
  unfold decoded
  cases sel : pick mark (raw m base h u) with
  | none => rfl
  | some q =>
    have eq : prefixKeep mark m base h i K q = K q := by
      rw [prefixKeep, if_pos ⟨u, le, sel⟩]
    change (if prefixKeep mark m base h i K q then some (answer (raw m base h u)) else none) =
      (if K q then some (answer (raw m base h u)) else none)
    rw [eq]

/-- The two mask fields of a placed visit, with the original selector and answer. -/
theorem Success.localSupply (win : Success mark visit m base h out i j fs p)
    (rf : ReplayFacts st visit S C R) (active : K p = true)
    (off : ∀ f ∈ fs, ∀ q, addrEq f.2 q f.1 → K q = false)
    {d : Dig} {r : Starts} {H : DigTab} (sel : FibTab) (answer : BitVec 256 → Answer)
    (line : ∀ n ≤ i, d.line (r m) n = base + (n : Salt))
    (background : ∀ n ≤ i, h (msg (d.line (r m) n) m) =
      sel ((d.line (r m) n,m),H (d.line (r m) n,m)))
    (support : ∀ n ≤ i, decoded mark K answer
      (sel ((d.line (r m) n,m),H (d.line (r m) n,m))) = H (d.line (r m) n,m)) :
    Retained S visit mark m base h i p (prefixKeep mark m base h i K) ∧
      ∀ n ≤ i, decoded mark (prefixKeep mark m base h i K) answer
        (sel ((d.line (r m) n,m),H (d.line (r m) n,m))) = H (d.line (r m) n,m) := by
  refine ⟨win.retainedPrefix rf active off, ?_⟩
  intro n hn
  have site : sel ((d.line (r m) n,m),H (d.line (r m) n,m)) = raw m base h n := by
    rw [← background n hn, raw, line n hn]
  refine Eq.trans ?_ (support n hn)
  rw [site]
  exact decoded_prefixKeep answer hn

#print axioms Success.localSupply
end
end Alias29.U2752.SignerLog.Reader.CapReplay
