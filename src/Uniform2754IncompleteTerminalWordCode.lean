import Uniform2754IncompleteTerminalMultiplicity
import Uniform2754IncompleteTerminalTraceRead
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteLaw (Spec)
variable {K V u : Finset (Fin n)} {σ τ : LabelOrder V}

def oldList (K : Finset (Fin n)) (x : Fin n → Choice) (i : Fin K.card) :=
  x ((number K).symm i).val

def newList (V u : Finset (Fin n)) (x : Fin n → Choice) (σ : LabelOrder V)
    (i : Fin V.card) : Bool × Choice :=
  (patternOf V u σ i,x (labelAt V σ i).val)

def wordCode (K V u : Finset (Fin n)) (x : Fin n → Choice) (σ : LabelOrder V) :=
  packNew V.card (newList V u x σ) (packOld K.card (oldList K x))

theorem wordSame {x y : Fin n → Choice} (h : wordCode K V u x σ = wordCode K V u y τ) :
    patternOf V u σ = patternOf V u τ := by
  funext i
  exact congrArg Prod.fst (congrFun (packNewInj h).1 i)

theorem wordRecover {x y : Fin n → Choice} (h : wordCode K V u x σ = wordCode K V u y σ) :
    ∀ i ∈ K ∪ V, x i = y i := by
  obtain ⟨a,b⟩ := packNewInj h
  intro i hi
  rcases mem_union.mp hi with m | m
  · have e := congrFun (packOldInj b) (number K ⟨i,m⟩)
    simpa only [oldList,Equiv.symm_apply_apply] using e
  have e := congrArg Prod.snd (congrFun a ((labelAt V σ).symm ⟨i,m⟩))
  simpa only [newList,Equiv.apply_symm_apply] using e

def legal (K V : Finset (Fin n)) (paid : Bool) (x : Fin n → Choice) :=
  (∀ i ∈ K, x i ∈ starters ×ˢ range 16) ∧
  (∀ i ∈ V, x i ∈ incomingSet paid ×ˢ range 16)

theorem wordMem (S : Spec) (p : ℕ → ℚ≥0 × ℚ≥0) (b j : ℕ)
    {paid : Bool} {x : Fin n → Choice} (h : legal K V paid x) :
    wordCode K V u x σ ∈ (histories S p b paid K.card V.card j).items := by
  apply packNewMem
  · apply packOldMem
    exact fun i => h.1 _ ((number K).symm i).property
  exact fun i => h.2 _ (labelAt V σ i).property

#print axioms wordSame
#print axioms wordRecover
#print axioms wordMem
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
