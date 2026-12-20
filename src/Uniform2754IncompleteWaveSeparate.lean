import Uniform2754IncompleteWaveMarginal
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
namespace EarlyCut
open Terminal
namespace Itinerary
variable {i : Itinerary n} {k : Fin 3} {B : ℕ} {bs : List Bool} {e w : Shape n}

theorem extTarget (stop : B ≤ 32) (h : i.extendsEnd k B bs e w) :
    e.1 = bs ++ w.1.drop 8 ∧ ∀ j ∉ i.own, e.2 j = ⟨0,0,[]⟩ := by
  obtain ⟨r,b,a,_,c,rfl,rfl,rfl⟩ := h
  constructor
  · change readBits r B (46-B) = _
    rw [splitTarget (by omega : B ≤ 44),c.fin.ending.bits,
      show readBits r 36 10 = readBits r 36 8 ++ readBits r 44 2 from splitRead r 36 8 2]
    exact congrArg (List.append (readBits r B (44-B))) (by
      symm
      simpa only [(readBitsOk _ _ _).1] using
        List.drop_left (l₁ := readBits r 36 8) (l₂ := readBits r 44 2))
  exact fun j hj => if_neg hj

def SingleBound (k : Fin 3) (n B : ℕ) :=
  ∀ (i : Itinerary n) (bs : List Bool) (w e : Shape n), i.extendsEnd k B bs e w →
    ∃ m : Fin n → ℚ, (∀ j ∈ i.own, 0 ≤ m j) ∧
      (∏ j ∈ i.own, m j) ≤ i.pathFee B * bits w i.endSet ∧
      ∀ j ∈ i.own, ∀ D : Finset Role,
        (∀ a ∈ D, ∃ v, i.extendsEnd k B bs v w ∧ v.2 j = a) →
        ∑ a ∈ D, roleMass a ≤ m j

theorem bridgeOfSingle (stop : B ≤ 32) (h : SingleBound k n B) : BridgeBound k n B := by
  intro i bs w A ext
  rcases A.eq_empty_or_nonempty with empty|⟨e,he⟩
  · rw [empty,sum_empty]
    exact mul_nonneg (pathNN i B) (prod_nonneg fun _ _ => by positivity)
  obtain ⟨m,nn,price,bound⟩ := h i bs w e (ext e he)
  refine le_trans (marginalLe i.own A m ?_ nn ?_) price
  · intro x hx y hy agree
    obtain ⟨tx,ox⟩ := extTarget stop (ext x hx)
    obtain ⟨ty,oy⟩ := extTarget stop (ext y hy)
    refine Prod.ext (tx.trans ty.symm) (funext fun j => ?_)
    by_cases hj : j ∈ i.own
    · exact agree j hj
    exact (ox j hj).trans (oy j hj).symm
  intro j hj D d
  apply bound j hj D
  intro a ha
  obtain ⟨v,hv,eq⟩ := d a ha
  exact ⟨v,ext v hv,eq⟩

#print axioms bridgeOfSingle
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
