import ReaderLinkExceptions2752

/-! ReaderLinkExterior2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open _root_.Alias29.U2752.Coupled (Cells Adaptive dest dest_at exchange sum_transfer)
variable {F : Finset Query}

abbrev CellTable (F : Finset Query) := Cells F → BitVec 256

structure TableTrace (F : Finset Query) (N : ℕ) where
  ask : CellTable F → Fin N → Option (Cells F)
  distinct : ∀ x i j q, ask x i = some q → ask x j = some q → i = j
  stable : ∀ x y i, (∀ j, j < i → ∀ q, ask x j = some q → x q = y q) → ask x i = ask y i

namespace TableTrace
variable (A : TableTrace F N)

def Fits (d : Tp N) (m : ℕ) (x : CellTable F) :=
  ∀ i : Fin N, i.val < m → ∀ q, A.ask x i = some q → x q = d i

theorem extend (d : Tp N) (m : ℕ) (hm : m ≤ N) : ∃ x, A.Fits d m x := by
  induction m with
  | zero => exact ⟨fun _ => 0,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ m ih =>
    obtain ⟨x,hx⟩ := ih (by omega)
    let k : Fin N := ⟨m,hm⟩
    have advance (y : CellTable F)
        (old : ∀ i : Fin N, i.val < m → ∀ q, A.ask x i = some q → x q = y q)
        (now : ∀ q, A.ask x k = some q → y q = d k) : A.Fits d (m+1) y := by
      intro i hi q ask
      rw [← A.stable x y i (fun j lt => old j (by omega))] at ask
      by_cases before : i.val < m
      · exact (old i before q ask).symm.trans (hx i before q ask)
      · have eq : i = k := Fin.ext (show i.val = m by omega)
        subst i
        exact now q ask
    cases e : A.ask x k with
    | none =>
      exact ⟨x,advance x (fun _ _ _ _ => rfl) (by simp [e])⟩
    | some c =>
      refine ⟨Function.update x c (d k),advance _ ?_ ?_⟩
      · intro i hi q hit
        have ne : q ≠ c := by
          intro eq
          subst q
          have same := A.distinct x i k c hit e
          exact (Nat.ne_of_lt hi) (congrArg Fin.val same)
        exact (Function.update_of_ne ne _ _).symm
      · intro q hit
        have eq := Option.some.inj (hit.symm.trans e)
        subst q
        exact Function.update_self _ _ _

def completion (d : Tp N) : CellTable F := Classical.choose (A.extend d N le_rfl)

theorem filled (d : Tp N) (i : Fin N) (q : Cells F) (h : A.ask (A.completion d) i = some q) :
    A.completion d q = d i :=
  Classical.choose_spec (A.extend d N le_rfl) i i.isLt q h

theorem earlier (d e : Tp N) (i : Fin N) (same : ∀ j, j < i → d j = e j) :
    A.ask (A.completion d) i = A.ask (A.completion e) i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    apply A.stable
    intro j lt q hit
    have eq := ih j lt (fun k before => same k (lt_trans before lt))
    exact (A.filled d j q hit).trans ((same j lt).trans
      (A.filled e j q (eq.symm.trans hit)).symm)

def adaptive : Adaptive (A := BitVec 256) F N where
  k d i := (A.ask (A.completion d) i).map Subtype.val
  pre d e i h := congrArg (Option.map Subtype.val) (A.earlier d e i h)
  inN := by
    intro d i q h
    obtain ⟨c,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact c.property
  distinct := by
    intro d i j q u v
    obtain ⟨c,hc,eq⟩ := Option.map_eq_some_iff.mp u
    obtain ⟨b,hb,same⟩ := Option.map_eq_some_iff.mp v
    have id : c = b := Subtype.ext (eq.trans same.symm)
    subst b
    exact A.distinct _ i j c hc hb

theorem replay (T : CellTable F) (d : Tp N) (i : Fin N) :
    A.ask (dest A.adaptive T d) i = A.ask (A.completion d) i := by
  symm
  apply A.stable
  intro j _ q hit
  have h : A.adaptive.k d j = some q.val := by simp [adaptive,hit]
  exact (A.filled d j q hit).trans (dest_at A.adaptive T d h q.property).symm

#print axioms extend
#print axioms filled
#print axioms earlier
#print axioms adaptive
#print axioms replay
end TableTrace
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
