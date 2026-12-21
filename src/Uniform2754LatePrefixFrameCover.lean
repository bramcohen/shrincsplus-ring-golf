import Uniform2754LatePrefixRepresent
import Uniform2754LatePrefixValidChild

/-! Choose one representative per realized choice and cover every
positive completion of the parent. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

variable {l r : List (Fin n)}

def children (k : Fin 3) (q : Tariff n j) (t : ℕ) (u : Frame n j)
    (μ : Fin n → ℕ) (p : ℚ) (D : Finset (Fin n)) (l : List (Fin n)) (w : Sample n j) :=
  ((offered k t u w).flatMap (oneRep (realized k q t u))).map (childFrame k t u μ p D l)

theorem children_valid (sound : SoundTrace k q) (hj : j < 44) (le : t ≤ j)
    (ok : Coherent k q t u) (z : Stable k q t u μ p D)
    (hw : w.hit q t u) (ids : Listed k t u μ l r w) :
    ∀ a ∈ children k q t u μ p D l w, Coherent k q (t+1) a := by
  intro a m
  obtain ⟨b,hit,rfl⟩ := List.mem_map.mp m
  obtain ⟨c,_,mem⟩ := List.mem_flatMap.mp hit
  have hb := (rep_spec mem).1
  exact valid_child sound hj le ok z hb (ids.change (z.same w b hw hb))

theorem children_cover (sound : SoundTrace k q) (le : t ≤ j)
    (z : Stable k q t u μ p D) (hw : w.hit q t u) (l : List (Fin n))
    (hv : v.hit q t u) :
    ∃ a ∈ children k q t u μ p D l w, Frame.holds (t+1) a v.x v.y v.tr := by
  have h := sound v hv.1
  have mem := offered_mem z hw hv h le
  have real : realized k q t u (v.pick k t) v := ⟨hv,rfl⟩
  obtain ⟨b,bm,hb,eq⟩ := rep_exists real
  have e := pick_refines z hb hv eq.symm h (sound b hb.1)
  refine ⟨childFrame k t u μ p D l b,?_,e.target,e.lanes,e.trace⟩
  exact List.mem_map.mpr ⟨b,List.mem_flatMap.mpr ⟨_,mem,bm⟩,rfl⟩

#print axioms children_valid
#print axioms children_cover
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
