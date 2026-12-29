import SignRestrictedStages2752

/-! The restricted stage program preserves the result and ordered calls on
permitted paths. See docs/reduction/SignTargetStages2752.md. -/
namespace Alias29.U2752.Signer.Scan.TargetStages.Restriction
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Uniform2752.Reuse.Mask (Addr)
open Uniform2752.SignRows (AddressStages Stages TreeResult)
open Uniform2752.Asked (calls calls_bind calls_pure)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

variable {α β L : Type} {h : Hash}

def Same (h : Hash) (x y : OracleComp HashSpec α) : Prop :=
  evalWithAnswerFn h x = evalWithAnswerFn h y ∧ calls h x = calls h y

theorem Same.refl (h : Hash) (x : OracleComp HashSpec α) : Same h x x := ⟨rfl,rfl⟩

theorem Same.bind {x y : OracleComp HashSpec α} {f g : α → OracleComp HashSpec β}
    (e : Same h x y) (k : Same h (f (evalWithAnswerFn h y)) (g (evalWithAnswerFn h y))) :
    Same h (x >>= f) (y >>= g) := by
  unfold Same
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, calls_bind, calls_bind, e.1, e.2, k.1, k.2]
  exact ⟨rfl,rfl⟩

def InRange (h : Hash) (u : Addr) (x : OracleComp HashSpec α) : Prop :=
  ∀ q ∈ calls h x, permitted u q

variable (F : Restriction)

theorem sameLeaf {u : Addr} {x : OracleComp HashSpec (TreeResult L ℕ)} {i : L}
    (ok : InRange h u (AddressStages.selectLeaf x i)) :
    Same h (AddressStages.selectLeaf (F.apply (permitted u) x) i)
      (AddressStages.selectLeaf x i) := by
  unfold InRange AddressStages.selectLeaf at ok
  rw [calls_bind, calls_pure, List.append_nil] at ok
  unfold AddressStages.selectLeaf
  refine Same.bind (x := F.apply (permitted u) x) (y := x) (F.same _ h x ok) ?_
  exact Same.refl _ _

/-- These hypotheses mention only the original program. A failed stage
does not require checking any of the programs below it. -/
structure Reached (h : Hash) (T : Stages ℕ Unit) (p : Place) : Prop where
  top : InRange h (.top p.2.2.2) (T.s3 p)
  middle : (T.r3 h p).2.1 = true → InRange h (.suffix p.2.2) (T.s2 p (T.r3 h p).2.2)
  bottom : (T.r3 h p).2.1 = true → (T.r2 h p).2.1 = true →
    InRange h (.branch p.2) (T.s1 p (T.r2 h p).2.2)
  owner : (T.r3 h p).2.1 = true → (T.r2 h p).2.1 = true → (T.r1 h p).2.1 = true →
    InRange h (.leaf p) (T.s0 p (T.r1 h p).2.2)

variable {v : MachineState} {sa : Salt} {a : BitVec 256} {p : Place}

theorem sameAttempt (ok : Reached h (S v sa a) p) :
    Same h (F.attempt v sa a p) (visit v sa a p) := by
  rw [F.compose, TargetStages.compose]
  unfold Stages.compose
  refine Same.bind (F.sameLeaf (x := (program v).ht2 p.2.2.2) (i := p.2.2.1)
    (u := .top p.2.2.2) ok.top) ?_
  split
  · rename_i h3
    refine Same.bind (F.sameLeaf (x := (program v).ht1 p.2.2 ((S v sa a).r3 h p).2.2)
      (i := p.2.1) (u := .suffix p.2.2) (ok.middle h3)) ?_
    split
    · rename_i h2
      refine Same.bind (F.sameLeaf (x := (program v).ht0 p.2 ((S v sa a).r2 h p).2.2)
        (i := p.1) (u := .branch p.2) (ok.bottom h3 h2)) ?_
      split
      · rename_i h1
        have e : Same h ((F.stages v sa a).s0 p ((S v sa a).r1 h p).2.2)
            ((S v sa a).s0 p ((S v sa a).r1 h p).2.2) :=
          F.same (permitted (.leaf p)) h _ (ok.owner h3 h2 h1)
        refine Same.bind e ?_
        exact Same.refl _ _
      · exact Same.refl _ _
    · exact Same.refl _ _
  · exact Same.refl _ _

end
end Alias29.U2752.Signer.Scan.TargetStages.Restriction
