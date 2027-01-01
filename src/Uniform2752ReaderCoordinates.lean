import Uniform2752ReaderRiskStages
import Uniform2752ReaderRiskCells

/-! Choose two distinct raw cells on one side. Every input on the
opposite side is preserved by edits there, including repeated inputs. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk.Coordinates
open Width Finset
open Uniform2754.Menu (Answer Label label mass)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2000

def index (i : Fin 25) (b : Bool) : Fin 5 :=
  ⟨coord i.val b, by
    have h := fits .w16 0 (by decide) i b
    cases b <;> exact h⟩

def chooseSide (i j : Fin 25) : Bool :=
  if index i false = index j false then true else false

theorem different {i j : Fin 25} (lt : i < j) :
    index i (chooseSide i j) ≠ index j (chooseSide i j) := by
  unfold chooseSide
  split
  · rename_i eq
    intro same
    have a : coord i.val false = coord j.val false := congrArg Fin.val eq
    have b : coord i.val true = coord j.val true := congrArg Fin.val same
    have h := inverse i
    rw [a,b,inverse j] at h
    exact (ne_of_lt lt) (Fin.ext h.symm)
  · assumption

variable {X K T : Type}
    (c : (Bool × Fin 5) ↪ K) (proj : Sample X K → T)

def Omitted : Prop :=
  ∀ z : Sample X K, ∀ t : K → Answer,
    (∀ k, k ∉ Set.range c → t k = z.2 k) → proj (z.1,t) = proj z

theorem editable (h : Omitted c proj) (z : Sample X K) (t : K → Answer)
    (u v : Bool × Fin 5) (fix : ∀ k, k ≠ c u → k ≠ c v → t k = z.2 k) :
    proj (z.1,t) = proj z :=
  h z t fun k out => fix k (fun e => out ⟨u,e.symm⟩) (fun e => out ⟨v,e.symm⟩)

theorem opposite (b : Bool) (k l : Fin 5) : c (!b,k) ≠ c (b,l) := by
  intro eq
  have e : (!b) = b := congrArg Prod.fst (c.injective eq)
  cases b <;> contradiction

theorem distinct {i j : Fin 25} (lt : i < j) :
    let b := chooseSide i j
    c (b,index i b) ≠ c (b,index j b) :=
  fun eq => different lt (congrArg Prod.snd (c.injective eq))

variable [DecidableEq K] [Fintype X] [Fintype K] [DecidableEq T]

def fibre (e : T) := univ.filter fun z => proj z = e

theorem stable_fibre (h : Omitted c proj) (e : T) (u v : Bool × Fin 5) :
    Stable (fibre proj e) (c u) (c v) := by
  intro z hz t fix
  exact mem_filter.mpr ⟨mem_univ _,(editable c proj h z t u v fix).trans (mem_filter.mp hz).2⟩

variable (H : Bool → Label → Label)

def zero (z : Sample X K) (u : Fin 25) (d : Bool) :=
  H d (label (z.2 (c (d,index u d))))

def fixedSide (i j : Fin 25) (b : Bool) (z : Sample X K) :=
  (zero c H z i (!b),zero c H z j (!b))

def part (e : T) (i j : Fin 25) (b : Bool) (vw : Label × Label) :=
  (fibre proj e).filter fun z => fixedSide c H i j b z = vw

theorem stable_part (h : Omitted c proj) (e : T) (i j : Fin 25) (b : Bool)
    (vw : Label × Label) :
    Stable (part c proj H e i j b vw) (c (b,index i b)) (c (b,index j b)) := by
  intro z hz t fix
  obtain ⟨base,side⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨stable_fibre c proj h e _ _ z base t fix,?_⟩
  have keep (u : Fin 25) : zero c H (z.1,t) u (!b) = zero c H z u (!b) := by
    change H (!b) (label (t (c (!b,index u (!b))))) = _
    rw [fix _ (opposite c b _ _) (opposite c b _ _)]
    rfl
  exact (Prod.ext (keep i) (keep j)).trans side

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk.Coordinates
