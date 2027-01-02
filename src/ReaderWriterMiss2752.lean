import Uniform2752PhysJob
import SignLogReaderOpening2752

/-! Retain the origin of every skipped address and failed payment.
See R9aWriter2752.md. -/
namespace Alias29.U2752.SignerLog.Reader
open Uniform2752.Digest (Place Mark pick)
open Uniform2752.PhysSelect (addrEq excluded)
open Uniform2752.GiveUp.Phys (selectPhys selectPhys_some)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig Starts DigTab)
open ShrincsGolf
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
noncomputable section

structure Plan where
  mark : Mark
  word : ℕ → BitVec 256
  retained : Place → Bool
  failed : ℕ → Stage → Prop
  excludes : ∀ i p f, pick mark (word i) = some p → failed i f →
    ∀ v, addrEq f v p → retained v = false

namespace Plan
def code : Stage → Fin 4
  | .third => 0
  | .second => 1
  | .first => 2
  | .owner => 3

def stage : Fin 4 → Stage
  | 0 => .third
  | 1 => .second
  | 2 => .first
  | _ => .owner

theorem roundtrip (f : Stage) : stage (code f) = f := by cases f <;> rfl

def address (f : Stage) (p : Place) : Set Place := {w | addrEq f w p}

theorem address_eq {f : Stage} {v p : Place} (eq : addrEq f v p) :
    address f p = address f v := by
  ext w
  change addrEq f w p ↔ addrEq f w v
  cases f <;> simp only [addrEq] at eq ⊢ <;> rw [eq]

variable (a : Plan)

def scan : Scan Place (Set Place) where
  place i := pick a.mark (a.word i)
  address l := address (stage l)
  paid i l := a.failed i (stage l)
  retained := a.retained
  answer i := (a.word i).toFin
  excluded := by
    intro i u l atU paid v same
    apply a.excludes i u (stage l) atU paid v
    change v ∈ address (stage l) u
    rw [same]
    change addrEq (stage l) v v
    cases stage l <;> rfl

structure Past (i j : ℕ) (fs : History Place) : Prop where
  length : fs.length = j
  source : ∀ e ∈ fs, ∃ u < i, pick a.mark (a.word u) = some e.1 ∧ a.failed u e.2
  missed : ∀ u < i, a.scan.Missed u

theorem start : a.Past 0 0 [] :=
  ⟨rfl,by simp,fun u hu => absurd hu (Nat.not_lt_zero _)⟩

variable {a} {i j : ℕ} {fs : History Place} {p : Place} {f : Stage}

theorem Past.skip (old : a.Past i j fs)
    (miss : selectPhys a.mark fs (a.word i) = none) : a.Past (i+1) j fs := by
  refine ⟨old.length,?_,?_⟩
  · intro e he
    obtain ⟨u,lt,src⟩ := old.source e he
    exact ⟨u,by omega,src⟩
  intro u hu
  by_cases eq : u = i
  · subst u
    intro v hv
    change pick a.mark (a.word i) = some v at hv
    have skip : excluded fs v := by
      by_contra no
      simp [selectPhys,hv,no] at miss
    obtain ⟨e,he,same⟩ := skip
    obtain ⟨k,lt,hit,failed⟩ := old.source e he
    refine Or.inr ⟨k,lt,e.1,code e.2,hit,?_,?_⟩
    · change a.failed k (stage (code e.2))
      rwa [roundtrip]
    · change address (stage (code e.2)) e.1 = address (stage (code e.2)) v
      rw [roundtrip]
      exact address_eq same
  exact old.missed u (by omega)

theorem Past.retry (old : a.Past i j fs)
    (selected : selectPhys a.mark fs (a.word i) = some p)
    (failure : a.failed i f) : a.Past (i+1) (j+1) ((p,f)::fs) := by
  have hit := (selectPhys_some selected).1
  refine ⟨by rw [List.length_cons,old.length],?_,?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨i,by omega,hit,failure⟩
    obtain ⟨k,lt,src⟩ := old.source e he
    exact ⟨k,by omega,src⟩
  intro u hu
  by_cases eq : u = i
  · subst u
    intro v _
    refine Or.inl ⟨code f,?_⟩
    change a.failed i (stage (code f))
    rwa [roundtrip]
  exact old.missed u (by omega)

theorem Past.winner (old : a.Past i j fs)
    (selected : selectPhys a.mark fs (a.word i) = some p)
    (live : a.retained p = true) (d : Dig) (r : Starts) (H : DigTab) (m : Message)
    (bound : i < d.T) (cells : ∀ k ≤ i, H (d.line (r m) k,m) = a.scan.cell k) :
    Winner a.scan d r H m i :=
  ⟨bound,cells,old.missed,p,(selectPhys_some selected).1,live⟩

#print axioms roundtrip
#print axioms address_eq
#print axioms start
#print axioms Past.skip
#print axioms Past.retry
#print axioms Past.winner
end Plan
end
end Alias29.U2752.SignerLog.Reader
