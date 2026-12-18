import Alias29ContactsAdvance
import Alias29Synthetic
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000

theorem modelDirect {H A : Type} (d : H → A → Draw) (w : Path) (b : ℕ) (j : H) (x : A)
    (v : ℕ) (r : Run) (z : Fin (radix b)) (hr : Models (d j x).path w (4*b) r)
    (hz : ∀ i : Fin 4, (d j x).digit (4*b+i.val)=vec b z i) :
    Contacts.residue d w (4*b) j x = (r.atom v).stay ∧
    offer d w (4*b) (fun _ => cap b) j x = offerAt b (r.atom v) z := by
  obtain ⟨a,e⟩ := modelAtom d w b j x v r z hr hz
  simp_rw [←offerIff] at e
  exact ⟨a,le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)⟩

theorem copiesRatio (r : Run) (m : Bool) :
    (r.atom (boost m)).copies * (if r.wide && m then 2 else 1) = (r.atom 2).copies ∧
    (r.atom 0).copies = (if r.wide then 0 else (r.atom 2).copies) := by
  cases r <;> cases m <;> simp [Run.atom,boost,Run.wide]

variable {X : Type} {u b : ℕ} {p : X → Path} {key : X → Fin u}
  {w : Path} {S : Finset X} {M : ℚ} {g : Stage}

def sector (p : X → Path) (w : Path) (b : ℕ) (S : Finset X) (r : Run) :=
  S.filter (fun x => Models (p x) w (4*b) r)

theorem menuCover (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ x ∈ S, ((p x).site 0).val < u) (hb : b < 11)
    (old : History p key w S b M g) (x : X) (hx : x ∈ S) :
    ∃ i : Fin (menu g u b).length, x ∈ sector p w b S ((menu g u b).get i) := by
  obtain ⟨r,h⟩ := classify (p x) w (4*b)
  have h' : x ∈ sector p w b S r := mem_filter.mpr ⟨hx,h⟩
  have m := (advance hu hw hp hb old (filter_subset _ S) ⟨x,h'⟩
    (r:=r) (fun _ hy => (mem_filter.mp hy).2) false).1
  obtain ⟨i,e⟩ := List.mem_iff_get.mp m
  exact ⟨i,e.symm ▸ h'⟩

theorem splitSum [DecidableEq X] {I : Type} [Fintype I] (A : Finset X) (sets : I → Finset X)
    (cover : ∀ x ∈ A, ∃ i, x ∈ sets i)
    (f : X → ℚ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ A, f x ≤ ∑ i, ∑ x ∈ sets i, f x := by
  calc
    _ ≤ ∑ x ∈ A, ∑ i, if x ∈ sets i then f x else 0 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨i,h⟩ := cover x hx
      have k := single_le_sum (s:=(univ : Finset I))
        (f:=fun j => if x ∈ sets j then f x else 0)
        (fun _ _ => by split <;> first | exact hf _ | exact le_rfl) (mem_univ i)
      simpa only [if_pos h] using k
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [←sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2) (fun x _ _ => hf x)
theorem weightedRun [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ x ∈ S, ((p x).site 0).val < u) (hb : b < 11)
    (old : History p key w S b M g) (nz : 0 ≤ M)
    (mark : Run → Bool) (f : X → Fin (radix b) → ℚ) (hf : ∀ x z, 0 ≤ f x z)
    (V : Run → Fin (radix b) → ℚ) (hv : ∀ r z, 0 ≤ V r z)
    (next : ∀ (r : Run) (T : Finset X) (N : ℚ), T ⊆ S → T.Nonempty →
      (∀ x ∈ T, Models (p x) w (4*b) r) →
      History p key w T (b+1) N (g.after b r (mark r)) →
      ∀ z, ∑ x ∈ T, f x z ≤ N * V r z) :
    (∑ x ∈ S, ∑ z, f x z) ≤
    M * ∑ i : Fin (menu g u b).length, ∑ z, let r := (menu g u b).get i
      cost g u b (mark r) r * V r z := by
  rw [mul_sum]
  refine (splitSum S _ (menuCover hu hw hp hb old) _ (fun x => sum_nonneg (fun z _ => hf x z))).trans ?_
  apply sum_le_sum
  intro i _
  let r := (menu g u b).get i
  let T := sector p w b S r
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro z _
  rw [←mul_assoc]
  rcases T.eq_empty_or_nonempty with e|ne
  · change (∑ x ∈ T, f x z) ≤ _
    rw [e,sum_empty]
    exact mul_nonneg (mul_nonneg nz (costPos ..)) (hv _ _)
  have m : ∀ x ∈ T, Models (p x) w (4*b) r := fun _ hx => (mem_filter.mp hx).2
  have a := advance hu hw hp hb old (filter_subset _ S) ne m (mark r)
  exact next r T _ (filter_subset _ S) ne m a.2 z

#print axioms weightedRun
#print axioms modelDirect
end
end Short2755.Primary.RootGame.Alias29.Reentry
