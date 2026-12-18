import Uniform2754ChainRepairGapRouted
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
variable {f : FrameOf} {p : Tapes (Fin n)} {t h R : ℕ} {g : ℤ}

def blockedBy (g : ℤ) (h R : ℕ) (S : Finset Spot) :=
  ∀ a : ℤ,0 ≤ a → a+R ≤ g*size h → ∃ z∈S,∃ x ∈ Ico a (a+R), x∈slotInterval g h z

def minimal (g : ℤ) (h R : ℕ) (S : Finset Spot) :=
  blockedBy g h R S ∧ ∀ U ⊂ S, ¬blockedBy g h R U

def freeRun (f : FrameOf) (p : Tapes (Fin n)) (t h R : ℕ) (g : ℤ) (a : ℤ) :=
  0 ≤ a ∧ a+R ≤ g*size h ∧ Ico a (a+R) ⊆ unpaid f p t h g

theorem noFree (lo : 29 ≤ n) (hi : n ≤ 73) (l : 12 ≤ t)
    (r : Many.roots f p t (46-t) g) (hg : 0 < g)
    (time : t+h ≤ 46) (sites : g*size h ≤ 1024)
    (short : Wave.residual n (firstU n) t h R < R) (a : ℤ) :
    ¬freeRun f p t h R g a := by
  rintro ⟨ha,ea,sub⟩
  by_cases last : t+h=46
  · have z := unpaidFirst (allBooks n lo hi) lo (by omega) l r hg time sites
    have k := card_le_card sub
    rw [Int.card_Ico] at k
    rw [Wave.residual,if_pos last] at z
    omega
  rw [Wave.residual,if_neg last] at short
  have frontier (x : ℤ) (m : x∈Ico a (a+R)) : f.openSite p t (46-t) h x := by
    obtain ⟨hy,u⟩ := mem_filter.mp (sub m)
    obtain ⟨a,b⟩ := mem_Ico.mp hy
    exact (Many.frontier f p t g r h (by omega) x a b).resolve_left u
  have z := Wave.Cyclic.vacanciesFirst (f:=f) (p:=p) (t:=t) (h:=h) (l:=a) (w:=R)
    (forecast n lo (by omega)).valid (allBooks n lo hi) time (by omega) (by omega)
    _ (Subset.rfl) frontier
  rw [Int.card_Ico] at z
  omega

theorem minimalOrFree (f : FrameOf) (p : Tapes (Fin n)) (t h R : ℕ) (g : ℤ) :
    (∃ S ⊆ occupied f p t h g,minimal g h R S) ∨ ∃ a,freeRun f p t h R g a := by
  by_cases e : blockedBy g h R (occupied f p t h g)
  · left
    let D := (occupied f p t h g).powerset.filter (blockedBy g h R)
    have m : D.Nonempty := ⟨_,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,e⟩⟩
    obtain ⟨S,u,v⟩ := exists_min_image D card m
    obtain ⟨s,d⟩ := mem_filter.mp u
    refine ⟨S,mem_powerset.mp s,d,fun T l q => ?_⟩
    exact not_lt.mpr (v T (mem_filter.mpr ⟨mem_powerset.mpr
      (l.1.trans (mem_powerset.mp s)),q⟩)) (card_lt_card l)
  right
  unfold blockedBy at e
  push Not at e
  obtain ⟨a,v,q,b⟩ := e
  refine ⟨a,v,q,fun x hx => mem_filter.mpr ⟨?_,?_⟩⟩
  · have := mem_Ico.mp hx
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  rintro ⟨i,hi,y,z,m,l,r⟩
  have k : (i,y) ∈ occupied f p t h g :=
    mem_filter.mpr ⟨(slotsMem _).mpr ⟨hi,m.1,m.2.1⟩,z,m⟩
  have ⟨lu,ru⟩ := mem_Ico.mp hx
  exact b _ k x hx (mem_Ico.mpr ⟨max_le (by omega) l,lt_min (by omega) r⟩)
#print axioms minimalOrFree
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

