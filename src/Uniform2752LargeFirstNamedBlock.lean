import Uniform2752LargeFirstForcedCount
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Paths Batch Cases Donor Ordering
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem tracks_count (k : Fin 3) (r : Ticket) (v : Fin q → Tape45 (Event.width k))
    (z : Fin 11) (f : Option (Fin q)) (L : Law) (a : Option (Fin 4)) (i : FirstState) (m : Fin 15)
    (x : Rank.Atoms (Paths.radix z.val) L a i m) :
    let C := sameSite (bundle45 k v) (Event.path k r) z
    let dirs := fun l (j : Fin 4) => (bundle45 k v).dir l (4*z.val+j.val)
    ∀ (hg : (C 0).card = i.1.val)
      (hb : (additional (freshSet C) f).card = m.val-must a), f.map (turn C) = a →
      let g := (Ordering.listing _ hg).choose
      let b := (Ordering.listing _ hb).choose
      let P := (∀ j, (x.2.1 j).2 = dirs (g j)) ∧
        (∀ j, (x.2.2.1 j).1.val = turn C (b j))
      (univ.filter fun y : (Fin (m.val-must a) → Fin 4 → Bool) × (Fin 4 → Bool) =>
        tracks k r v z f (L := L) (a := a) (i := i) (m := m)
          (x.1,Rank.padSamples (f := a) y.1 y.2 x.2)).card =
        @ite ℕ P (Classical.propDecidable P) ((∏ j, Rank.dirMatches (x.2.2.1 j).1.val.succ (x.2.2.1 j).2 (dirs (b j))) *
          (if a.isSome then Rank.forcedMatches a x.2.2.2 (Rank.forcedWord dirs f) else 16)) 0 := by
  intro C dirs hg hb eq g b P
  refine Eq.trans ?_ (Rank.pad_pair_count x.2.2.1 (fun j => dirs (b j))
    a x.2.2.2 (Rank.forcedWord dirs f) P)
  refine Rank.same_card _ _ _ _ fun y => ?_
  have forced := Rank.forced_iff dirs f (turn C) a eq x.2.2.2 y.2
  constructor
  · rintro ⟨g',b',⟨_,rfl⟩,⟨_,rfl⟩,_,_,_,_,ent,arr,last⟩
    exact ⟨⟨ent,fun j => (arr j).1⟩,fun j => (arr j).2,forced.mp last⟩
  rintro ⟨⟨ent,slots⟩,arr,last⟩
  have eg := (Ordering.listing _ hg).choose_spec
  have eb := (Ordering.listing _ hb).choose_spec
  exact ⟨g,b,⟨hg,rfl⟩,⟨hb,rfl⟩,eg.1,eg.2,eb.1,eb.2,ent,
    fun j => ⟨slots j,arr j⟩,forced.mpr last⟩

end Refresh
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Rank

def alignment {q n m : ℕ} {S : Miss} (x : Fin m → ↥S × Draw n)
    (slot : Fin q → Fin 4) (dirs : Fin q → Fin 4 → Bool)
    (b : Fin m → Fin q) (E : Prop) (F : ℕ) :=
  let P := E ∧ (∀ i, (x i).1.val = slot (b i))
  @ite ℕ P (Classical.propDecidable P)
    ((∏ i, dirMatches (x i).1.val.succ (x i).2 (dirs (b i))) * F) 0

theorem align_permute {q n m : ℕ} {S : Miss} (x : Fin m → ↥S × Draw n)
    (slot : Fin q → Fin 4) (dirs : Fin q → Fin 4 → Bool)
    (b : Fin m → Fin q) (E : Prop) (F : ℕ) (e : Equiv.Perm (Fin m)) :
    alignment (x ∘ e) slot dirs b E F =
      alignment x slot dirs (b ∘ e.symm) E F := by
  have slots : (∀ i, ((x ∘ e) i).1.val = slot (b i)) ↔
      ∀ i, (x i).1.val = slot ((b ∘ e.symm) i) := by
    constructor
    · intro h j
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (e.symm j)
    intro h j
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using h (e j)
  simp only [alignment,slots]
  split
  · congr 1
    rw [← Equiv.prod_comp e (fun j => dirMatches (x j).1.val.succ (x j).2 (dirs ((b ∘ e.symm) j)))]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rfl

theorem align_labels {q n m : ℕ} {S : Miss} (x : Fin m → ↥S × Draw n)
    (slot : Fin q → Fin 4) (dirs : Fin q → Fin 4 → Bool)
    (b : Fin m → Fin q) (hb : Function.Injective b) (E : Prop) (F : ℕ) :
    (∑ e : Equiv.Perm (Fin m), alignment (x ∘ e) slot dirs b E F) ≤
      ∑ g : Fin m → Fin q with Function.Injective g ∧ univ.image g = univ.image b,
        alignment x slot dirs g E F := by
  let h := fun e : Equiv.Perm (Fin m) => b ∘ e.symm
  have inj : Function.Injective h := by
    intro e f eq
    have ef : e.symm = f.symm := Equiv.ext (fun i => hb (congrFun eq i))
    exact congrArg Equiv.symm ef
  have sub : univ.image h ⊆ univ.filter fun g => Function.Injective g ∧
      univ.image g = univ.image b := by
    intro g hg
    obtain ⟨e,_,rfl⟩ := mem_image.mp hg
    refine mem_filter.mpr ⟨mem_univ _,hb.comp e.symm.injective,?_⟩
    ext l
    simp only [h,mem_image,mem_univ,true_and,Function.comp_apply]
    exact ⟨fun ⟨i,hi⟩ => ⟨_,hi⟩,fun ⟨i,hi⟩ => ⟨e i,by rw [e.symm_apply_apply,hi]⟩⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
  rw [sum_image inj.injOn]
  exact le_of_eq (sum_congr rfl fun e _ => align_permute x slot dirs b E F e)

end Rank
namespace Tariff
open Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem block_named (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (z : Fin 11) :
    let C := sameSite (bundle45 k v) (Event.path k r) z
    let dirs := fun l (j : Fin 4) => (bundle45 k v).dir l (4*z.val+j.val)
    let a := compulsory c z
    let m := (t.arrivals z).val - must a
    let F := if a.isSome then Rank.forcedMatches a (x z).2.2.2 (Rank.forcedWord dirs (labels z)) else 16
    ∀ (hg : (C 0).card = (t.state z.castSucc).1.val),
      (additional (freshSet C) (labels z)).card = m → (labels z).map (turn C) = a →
      let g := (Ordering.listing _ hg).choose
      let E := ∀ j, ((x z).2.1 j).2 = dirs (g j)
      (∑ e, (univ.filter (p.blockMatch k t r v c labels x z e)).card) ≤
        ∑ b : Fin m → Fin q with Function.Injective b ∧
          univ.image b = additional (freshSet C) (labels z),
          Rank.alignment (x z).2.2.1 (turn C) dirs b E F := by
  intro C dirs a m F hg hb eq g E
  let b := (Ordering.listing _ hb).choose
  have ib : Function.Injective b := (Ordering.listing _ hb).choose_spec.1
  have im : univ.image b = additional (freshSet C) (labels z) :=
    (Ordering.listing _ hb).choose_spec.2
  have hl := Rank.align_labels (x z).2.2.1 (turn C) dirs b ib E F
  rw [im] at hl
  refine le_trans (le_of_eq (sum_congr rfl fun e _ => ?_)) hl
  let y := (x z).2
  have hc := tracks_count k r v z (labels z) ((p.rates k).law z) a
    (t.state z.castSucc) (t.arrivals z) ((x z).1,y.1,y.2.1 ∘ e,y.2.2) hg hb eq
  refine Eq.trans ?_ hc
  exact Rank.same_card _ _ _ _ fun _ => Iff.rfl

end Tariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
