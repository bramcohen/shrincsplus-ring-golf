import Uniform2752ExposedRowsAdjusted
import Uniform2754ImagesFill

namespace Uniform2752.ExposedRows
open ShrincsGolf OracleComp OracleComp.EvalDist
open _root_.Alias29.U2754.Images
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

theorem refill (D : Finset Query) (s : BitVec 128)
    (cover : ∀ a, request s a ∈ D) (y : D → BitVec 256) :
    install s D cover (gather (y ∘ select s D cover)) y = y := by
  let r := gather (y ∘ select s D cover)
  have eq : install s D cover r y ∘ select s D cover = y ∘ select s D cover :=
    gather_bij.1 (read_installed s D cover r y)
  funext i
  by_cases h : ∃ a, request s a = i.val
  · obtain ⟨a, ha⟩ := h
    have hi : select s D cover a = i := Subtype.ext ha
    rw [← hi]
    exact congrFun eq a
  · exact untouched s D cover r y i (fun a e => h ⟨a, e⟩)

theorem installed_iff {At As Ab Ao : Type} (D : Finset Query)
    (seed : SecretKey → BitVec 128)
    (cover : ∀ k a, request (seed k) a ∈ D)
    (exposed : Set D)
    (law : ProbComp (RawTable × (SecretKey × (D → BitVec 256))))
    (T : SecretKey → At → (D → BitVec 256) → Prop)
    (S : SecretKey → As → (D → BitVec 256) → Prop)
    (B : SecretKey → Ab → (D → BitVec 256) → Prop)
    (O : SecretKey → Ao → (D → BitVec 256) → Prop) :
    Nonempty (InstalledRowsPremise RawTable (BitVec 256) At As Ab Ao D
      (fun r k => install (seed k) D (cover k) r) exposed law
      (fun _ => T) (fun _ => S) (fun _ => B) (fun _ => O)) ↔
    ∀ k l y, (∀ t, T k t y ↔ T l t y) ∧ (∀ s, S k s y ↔ S l s y) ∧
      (∀ b, B k b y ↔ B l b y) ∧ (∀ p, O k p y ↔ O l p y) := by
  constructor
  · rintro ⟨H⟩ k l y
    let r (j : SecretKey) := gather (y ∘ select (seed j) D (cover j))
    have same (j : SecretKey) :
        install (seed j) D (cover j) (r j)
          (fun d => if d ∈ exposed then y d else y d) = y := by
      simp only [ite_self]
      exact refill D (seed j) (cover j) y
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a
      have hk := H.rec_top (r k) k y y a
      have hl := H.rec_top (r l) l y y a
      rw [same k] at hk
      rw [same l] at hl
      exact hk.trans hl.symm
    · intro a
      have hk := H.rec_suffix (r k) k y y a
      have hl := H.rec_suffix (r l) l y y a
      rw [same k] at hk
      rw [same l] at hl
      exact hk.trans hl.symm
    · intro a
      have hk := H.rec_branch (r k) k y y a
      have hl := H.rec_branch (r l) l y y a
      rw [same k] at hk
      rw [same l] at hl
      exact hk.trans hl.symm
    · intro a
      have hk := H.rec_owner (r k) k y y a
      have hl := H.rec_owner (r l) l y y a
      rw [same k] at hk
      rw [same l] at hl
      exact hk.trans hl.symm
  · intro h
    exact ⟨{
      B₀ := Unit
      obs := fun _ => ()
      obs_exposed := fun _ _ _ => rfl
      bt := fun _ t y => ∀ k, T k t y
      bs := fun _ t y => ∀ k, S k t y
      bb := fun _ t y => ∀ k, B k t y
      bo := fun _ t y => ∀ k, O k t y
      rec_top := fun _ k _ y a =>
        ⟨fun p l => ((h k l y).1 a).mp p, fun p => p k⟩
      rec_suffix := fun _ k _ y a =>
        ⟨fun p l => ((h k l y).2.1 a).mp p, fun p => p k⟩
      rec_branch := fun _ k _ y a =>
        ⟨fun p l => ((h k l y).2.2.1 a).mp p, fun p => p k⟩
      rec_owner := fun _ k _ y a =>
        ⟨fun p l => ((h k l y).2.2.2 a).mp p, fun p => p k⟩
      B := Unit
      keep := id
      joint := (fun z => (z, ())) <$> law
      joint_fst := by
        rw [← LawfulFunctor.comp_map]
        exact LawfulFunctor.id_map _
      rec_keep := fun _ _ => rfl
    }⟩

#print axioms refill
#print axioms installed_iff

end Uniform2752.ExposedRows
