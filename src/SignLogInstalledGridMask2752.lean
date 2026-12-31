import SignLogInstalledGridColumn2752
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open _root_.Alias29.Images.FieldTree (packHdr0)
open ShrincsGolf Finset OracleComp OracleSpec OracleComp.EvalDist
open Uniform2754.Compiler
open _root_.Alias29.U2752
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open scoped Classical BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 10000
variable {E I V C : Type} [Fintype E] [Fintype I] [Fintype V]

def StableCounts (coin : E → C) (A : E → I → Prop) (H : E → I → V) :=
  ∀ c m h z, Fintype.card {e // (coin e,A e,H e) = (c,m,h)} ≤
    Fintype.card {e // (coin e,A e,H e) = (c,m,overlay m h z)}

theorem overlay_count (coin : E → C) (A : E → I → Prop) (H : E → I → V)
    (stable : StableCounts coin A H) (c : C) (y : I → V) :
    Fintype.card {w : E × (I → V) //
      (coin w.1,overlay (A w.1) (H w.1) w.2) = (c,y)} =
      Fintype.card {e // (coin e,H e) = (c,y)} * Fintype.card (I → V) := by
  let Y := I → V
  let J := (C × (I → Prop) × Y) × Y
  let tag := fun e => (coin e,A e,H e)
  let key := fun w : E × Y => (tag w.1,w.2)
  let flip : J → J := fun ⟨⟨a,m,h⟩,z⟩ => ((a,m,overlay m h z),overlay m z h)
  have undo : Function.Involutive flip := by
    rintro ⟨⟨a,m,h⟩,z⟩
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) ?_
    · change overlay m (overlay m h z) (overlay m z h) = h
      funext i
      by_cases hi : m i <;> simp [overlay,hi]
    · change overlay m (overlay m z h) (overlay m h z) = z
      funext i
      by_cases hi : m i <;> simp [overlay,hi]
  let F := fun k : J => {e // tag e = k.1}
  let pick (k : J) : F k ↪ F (flip k) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le
      (stable k.1.1 k.1.2.1 k.1.2.2 k.2))
  let out (w : E × Y) := pick (key w) ⟨w.1,rfl⟩
  let f (w : E × Y) := ((out w).val,(flip (key w)).2)
  have mark (w) : key (f w) = flip (key w) := Prod.ext (out w).property rfl
  have inj : Function.Injective f := by
    intro u v eq
    have same := undo.injective ((mark u).symm.trans ((congrArg key eq).trans (mark v)))
    have aux (k l : J) (e : k = l) (a : F k) (b : F l)
        (h : (pick k a).val = (pick l b).val) : a.val = b.val := by
      subst l
      exact congrArg Subtype.val ((pick k).injective (Subtype.ext h))
    exact Prod.ext (aux _ _ same ⟨u.1,rfl⟩ ⟨v.1,rfl⟩ (congrArg Prod.fst eq))
      (congrArg Prod.snd same)
  let π := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  let p := fun w : E × Y => (coin w.1,H w.1) = (c,y)
  let splitFibre : Subtype p ≃ {e // (coin e,H e) = (c,y)} × Y :=
    ⟨fun w => (⟨w.val.1,w.property⟩,w.val.2),fun t => ⟨(t.1.val,t.2),t.1.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [← Fintype.card_prod, ← Fintype.card_congr splitFibre]
  apply Fintype.card_congr
  refine π.subtypeEquiv ?_
  intro w
  have h : (coin (π w).1,H (π w).1) =
      (coin w.1,overlay (A w.1) (H w.1) w.2) :=
    congrArg (fun k : J => (k.1.1,k.1.2.2)) (mark w)
  unfold p
  rw [h]

def ColumnLaw.ofStable {K : Type} {live : E → Prop} {D : Finset Query}
    (P : Template K V live) (coin : E → Coins) (orig : E → Half → Half → Tables D)
    (A : Half → Half → E → D → Prop) (H : Half → Half → E → Tables D)
    (masks : ∀ i j (u : {e // live e}), A i j u.val = P.mask i j D u)
    (fixed : ∀ i j (u : {e // live e}), compatible (A i j u.val)
      (H i j u.val) (P.fixedTable i j D u))
    (stable : ∀ i j, StableCounts coin (A i j) (H i j))
    (joint : ∀ i j c (y : Tables D),
      Fintype.card {e // (coin e,H i j e) = (c,y)} =
      Fintype.card {e // (coin e,orig e i j) = (c,y)}) :
    ColumnLaw P coin orig where
  sample i j e z := overlay (A i j e) (H i j e) z
  live_eq i j u z := by
    rw [← masks i j u]
    funext x
    by_cases h : A i j u.val x
    · exact (if_pos h).trans (if_pos h).symm
    · exact (if_neg h).trans ((fixed i j u x h).trans (if_neg h).symm)
  law i j c y := by
    exact (overlay_count coin (A i j) (H i j) (stable i j) c y).trans
      (congrArg (fun n => n * Fintype.card (Tables D)) (joint i j c y))

#print axioms overlay_count
#print axioms ColumnLaw.ofStable
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
