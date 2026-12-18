import Uniform2754ChainRepairGapShortMenu
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {k : Fin 3} {z x : Core k} {b c : ℕ} {A S T : Finset (Core k)}
    {M : ℚ} {r : Choice} {g : Status}

def includeSlice (b c : ℕ) (z : Core k) (A : Finset (Core k)) (r : Choice) :=
  if r.shape=.dark then A else if (r.shape.atSlot 3).live then lifted b c z A r
  else extend (routeOf k) (routeOf k z) A b r

def shortCost (u b c : ℕ) (g : Status) (mark : Bool) (r : Choice) :=
  if r.shape=.dark then (1:ℚ) else if (r.shape.atSlot 3).live then
    cost g u b mark r * 2^(4*b+4-(4*b+c+1))
  else cost g u b mark r

theorem includeMem (m : x∈A) (h : Short b c z x r) : x∈includeSlice b c z A r := by
  unfold Short at h
  unfold includeSlice
  split_ifs at h ⊢
  · exact m
  · exact mem_filter.mpr ⟨m,h.2⟩
  rw [extend,if_neg (by assumption)]
  exact mem_filter.mpr ⟨m,h.2.2⟩

theorem deliver (u : Package (routeOf k) Prod.fst (routeOf k z) S A b M g)
    (ne : T.Nonempty) (sub : T⊆S) (fit : ∀ x∈T,Short b c z x r)
    (hb : b<11) (mark : Bool) (ok : Available r.radius (r.shape.finalBit-1) mark) :
    Slice k (includeSlice b c z A r) (routeOf k z) (4*b+c)
      (M*shortCost (Event.width k) b c g mark r) (g.after b r mark) := by
  obtain ⟨x,m⟩ := ne
  have hw : ((routeOf k z).site 0).val<Event.width k := z.1.isLt
  by_cases e : r.shape=.dark
  · rw [includeSlice,shortCost,Status.after,if_pos e,if_pos e,if_pos e,mul_one]
    refine darkSlice u hw (by omega) (Bool.eq_false_iff.mpr fun l => ?_)
    have h := (sameCenter (routeOf k x) (routeOf k z) (4*b) 0).mpr
      ((u.carry.2.1 x (sub m)).mpr l)
    have f := fit x m
    rw [Short,if_pos e] at f
    rw [f 0 (Nat.zero_le _)] at h
    contradiction
  rw [includeSlice,shortCost,Status.after,if_neg e,if_neg e,if_neg e]
  simp only [Short,if_neg e] at fit
  by_cases alive : (r.shape.atSlot 3).live=true
  · simp only [if_pos alive] at fit ⊢
    rw [←mul_assoc]
    exact liftBound u ⟨x,m⟩ sub (fun _ h => (fit _ h).2) alive hb mark ok
  simp only [if_neg alive] at fit ⊢
  have p := u.progress (widthOK k) hw hb sub ⟨x,m⟩ (fun _ h => (fit _ h).2.2) mark ok
  rw [Status.after,if_neg e,if_neg alive] at p
  obtain ⟨_,_,_,_,_,h⟩ := p.carry
  obtain ⟨v,_,i,d,q,t⟩ := h.2
  refine ⟨p.stable,(le_div_iff₀ (prepaidPos d)).mp (sparseCount v),by intro f;contradiction,
    by intro f;contradiction,?_⟩
  intro a j rad tag eq
  cases eq
  have := (fit x m).2.1
  exact ⟨i,by omega,d,q,t⟩
#print axioms deliver
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
