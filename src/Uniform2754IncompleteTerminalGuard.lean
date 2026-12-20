import Uniform2754IncompleteTerminalCapacity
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
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
open Partial

def newcomer (k : Fin 3) (r : Ticket) (b : Bucket n) (s : Finset (Fin n)) :=
  s.filter fun i => fresh k r (b i)

def survivor (k : Fin 3) (r : Ticket) (b : Bucket n) (s : Finset (Fin n)) :=
  s.filter fun i => (Event.path k (b i)).site 44 = (Event.path k r).site 44

def guards (k : Fin 3) (r : Ticket) (b : Bucket n) (s : Finset (Fin n)) :=
  Guard (fun i : s => Event.terminal k (b i.val)) (Event.terminal k r)

theorem keepFresh (lo : 36 ≤ B) (ok : needed B k r b s) {t : Finset (Fin n)}
    (sub : t ⊆ s) (g : guards k r b t) : newcomer k r b s ⊆ t := by
  intro i hi
  obtain ⟨m,f⟩ := mem_filter.mp hi
  by_contra h
  apply ok.2 i m
  constructor
  · intro a
    obtain ⟨u,p⟩ := (Masks.splitGuard _ _).mp g a
    exact ⟨u.val,mem_erase.mpr ⟨fun eq => h (eq ▸ u.property),sub u.property⟩,p⟩
  intro j l u
  rcases ok.1.2 j l u with ⟨x,hx,d⟩ | ⟨xs,tr,sup⟩
  · refine Or.inl ⟨x,mem_erase.mpr ⟨?_,hx⟩,d⟩
    rintro rfl
    exact freshQuietAt lo f (directActive l u d)
  refine Or.inr ⟨xs,tr,?_⟩
  intro a ha
  refine mem_erase.mpr ⟨?_,sup a ha⟩
  rintro rfl
  exact noGuard (lo.trans l) u tr ha f.1

theorem chooseGuard (lo : 36 ≤ B) (ok : needed B k r b s) :
    ∃ t ⊆ survivor k r b s, t.card + (newcomer k r b s).card ≤ 4 ∧
      guards k r b (t ∪ newcomer k r b s) := by
  have g : guards k r b s := by
    apply (Masks.splitGuard _ _).mpr
    intro i
    obtain ⟨x,hx,p⟩ := ok.1.1 i
    exact ⟨⟨x,hx⟩,p⟩
  obtain ⟨v,small,gv,eff⟩ := fourGuard g
  let t := v.image Subtype.val
  have sub : t ⊆ s := by
    intro i m
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact x.property
  have gt : guards k r b t := by
    apply (Masks.splitGuard _ _).mpr
    intro i
    obtain ⟨x,hx⟩ := (Masks.splitGuard _ _).mp gv i
    exact ⟨⟨x.val.val,mem_image_of_mem _ x.property⟩,hx⟩
  let d := newcomer k r b s
  have inc : d ⊆ t := keepFresh lo ok sub gt
  refine ⟨t \ d,?_,?_,?_⟩
  · intro i hi
    obtain ⟨m,z⟩ := mem_sdiff.mp hi
    refine mem_filter.mpr ⟨sub m,?_⟩
    by_contra ne
    apply z
    apply mem_filter.mpr
    refine ⟨sub m,?_,ne⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact eff x hx
  · rw [←card_union_of_disjoint (show Disjoint (t \ d) d from sdiff_disjoint),sdiff_union_of_subset inc]
    exact card_image_le.trans small
  rwa [sdiff_union_of_subset inc]

#print axioms chooseGuard
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
