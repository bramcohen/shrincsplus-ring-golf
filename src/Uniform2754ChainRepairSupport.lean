import Uniform2754ChainRepairJoint
import Uniform2754ChainRepairMatch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

variable {H : Type} [Fintype H] [DecidableEq H] {a : H → Path} {w : Path} {s : ℕ}

def centersAt (a : H → Path) (w : Path) (t : ℕ) :=
  univ.filter fun i => (a i).site t=w.site t

theorem incoming : centersAt a w s ⊆ busy a w s := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,fun h => ?_⟩
  have c := (sameCenter (a i) w s 0).mpr (mem_filter.mp hi).2
  rw [h.2 0 (by decide)] at c
  contradiction
theorem outgoing : centersAt a w (s+4) ⊆ busy a w s := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,fun h => ?_⟩
  have c := (sameCenter (a i) w s (3+1)).mpr (mem_filter.mp hi).2
  rw [←carry,h.2 3 (by decide)] at c
  contradiction

variable {q z : ℕ} {k : Fin 3} {x : _root_.Alias29.Digest.Ticket} {b : Sample H}
    {ys : Offer H}

def marksOf (ys : Offer H) := (ys.flatten.map Prod.fst).toFinset

theorem fits.shape (e : fits q z k b x s ys) :
    Disjoint (direct k b x s) (marksOf ys) ∧ (marksOf ys).card=ys.flatten.length ∧
      (marksOf ys).card≤8 := by
  have u := e.1.distinct
  have v := List.toFinset_card_of_nodup u.1
  rw [List.length_map] at v
  have hh : (gaps k b x s).length ≤ 4 := List.length_filter_le ..
  refine ⟨u.2,v,?_⟩
  rw [marksOf,v]
  exact e.1.card.2.1.trans (by omega)

def survivors (k : Fin 3) (b : Sample H) (x : _root_.Alias29.Digest.Ticket) (s : ℕ) :=
  centersAt (Event.path k ∘ b) (Event.path k x) (s+4)

theorem fits.net (e : fits q z k b x s ys) (T : Finset H) :
    let A := direct k b x s
    let R := marksOf ys
    let U := T \ survivors k b x s
    (A ∪ R ∪ T).card = A.card+ys.flatten.length+
        (U.card-((U ∩ R).card+(U ∩ A).card)) := by
  let A := direct k b x s
  let R := marksOf ys
  have h : survivors k b x s ⊆ A := outgoing
  have same : A ∪ R ∪ T = A ∪ R ∪ (T \ survivors k b x s) := by
    ext i
    simp only [mem_union,mem_sdiff]
    have key : i ∈ survivors k b x s → i ∈ A := fun v => h v
    tauto
  dsimp only
  rw [same,netSupport e.shape.1,e.shape.2.1]

theorem fits.multiplicity (e : fits q z k b x s ys) (L : Finset H)
    (r h : ℕ) (S : Finset (Finset H))
    (ok : ∀ T∈S, Disjoint (survivors k b x s) T ∧ T.card=h ∧
      T∩marksOf ys=L ∧ (T∩direct k b x s).card=r) :
    S.card * h.factorial ≤
      ((direct k b x s).card-(survivors k b x s).card).choose r *
        h.descFactorial (L.card+r) *
        (Fintype.card H - (direct k b x s).card - ys.flatten.length).descFactorial (h-(L.card+r)) := by
  have u := reuseCounts e.shape.1 (K:=survivors k b x s) outgoing L r h S ok
  rwa [e.shape.2.1] at u
#print axioms fits.net
#print axioms fits.multiplicity
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair

