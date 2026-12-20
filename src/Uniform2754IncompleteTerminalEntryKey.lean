import Uniform2754IncompleteTerminalPhysicalChain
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
variable {B w M : ℕ} {bs : List Bool} {e z : Shape n} {s u : Finset (Fin n)}

theorem coveredCongr {I : List ℕ} (h : coveredRows B bs w u e I s)
    (eq : ∀ i ∈ s, e.2 i = z.2 i) : coveredRows B bs w u z I s := by
  induction I generalizing s with
  | nil => exact h
  | cons i I ih =>
    rw [coveredRows] at h ⊢
    obtain ⟨v,sub,l,a,⟨q,hq,fit⟩,r⟩ := h
    refine ⟨v,sub,l,a,⟨q,hq,?_,fit.2⟩,ih r (fun j hj => eq j (mem_sdiff.mp hj).1)⟩
    intro j
    have m : orderedName q.2.1 j ∈ v := by
      have mem := mem_image_of_mem (orderedName q.2.1) (mem_univ j)
      rwa [fit.2] at mem
    exact (fit.1 j).trans (eq _ (sub m))

namespace Entry

def trim (e : Entry n) : Entry n :=
  { e with shape := ([],fun i => if i ∈ e.repairs then e.shape.2 i else ⟨0,0,[]⟩) }

def clean (e : Entry n) := e.trim = e

theorem trimmed (e : Entry n) : e.trim.clean := by
  simp [clean,trim]
  funext i
  split <;> rfl

theorem trimRole (e : Entry n) (i : Fin n) (hi : i ∈ e.repairs) :
    e.trim.shape.2 i = e.shape.2 i := by simp [trim,hi]

theorem validTrim {a : Entry n} {paid : Bool} {K : Finset (Fin n)}
    (h : a.valid B bs w paid K s u) : a.trim.valid B bs w paid K s u :=
  ⟨h.arrivals,h.repairs,h.mem,h.off,h.mask,h.state,
    coveredCongr h.rows (fun i hi => (a.trimRole i hi).symm)⟩

theorem cleanEq {a b : Entry n} (ca : a.clean) (cb : b.clean) (eq : a.agrees b)
    {K : Finset (Fin n)} (x : maskState (K ∪ a.arrivals) a.runs a.mask)
    (y : maskState (K ∪ b.arrivals) b.runs b.mask) : a = b := by
  obtain ⟨v,h,r,t⟩ := eq
  rw [←v,←r] at y
  have m := maskUnique x y
  have shapes : a.trim.shape = b.trim.shape := by
    refine Prod.ext (by rfl) ?_
    funext i
    simp only [trim,←h]
    split
    · rename_i hi
      exact congrFun t ⟨i,hi⟩
    rfl
  rw [←show a.trim = a from ca,←show b.trim = b from cb]
  exact congrArg₂ (fun (x : Fin n → Choice) (e : Shape n) =>
    Entry.mk x e a.arrivals a.repairs a.mask) r shapes |>.trans
      (by rw [v,h,m];rfl)

#print axioms validTrim
#print axioms cleanEq
end Entry
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
