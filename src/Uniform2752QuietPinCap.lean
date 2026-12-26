import Alias29ContactsDraw
import Alias29ContactsSparse

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the fixed-pin row of the guard table of `docs/reduction/Uniform2754WorkerThreeQuiet.md` §3
("For a fixed pin the common time-four site and suffix injectivity give size ≤ P and at most ⌈P / 2049⌉ ≤ P / 2048 per site by
`fiberCap`", `P = 2^40`).
Statement first. `pinSuffix p : Bits 40` is `fun i => p.dir (4 + i)`.
`pinned_site_cap`: for a family of paths `p : X → Path`, `S` with `Sparse p blank S 4 (2^40)`, all members at the same site `s4`
at time `4`, and any `r`:
`(S.filter (fun x => ((p x).site 44).val = r)).card ≤ ceiling (2^40)`.
`pinned_site_cap_mul`: the same set has `card * 2048 ≤ 2^40`.
The hypotheses are jointly satisfiable (for example `S = ∅`, or one helper). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- The `40` directions after time `4`. -/
def pinSuffix (p : Path) : Bits 40 := fun i => p.dir (4 + i.val)

theorem pinned_site_cap {X : Type} (p : X → Path) (S : Finset X)
    (hs : Sparse p (blank : X → Unit) S 4 ((2 : ℚ) ^ 40)) (s4 r : ℕ)
    (hs4 : ∀ x ∈ S, ((p x).site 4).val = s4) :
    (S.filter (fun x => ((p x).site 44).val = r)).card ≤ ceiling (2 ^ 40) := by
  have hmap : ∀ x ∈ S.filter (fun x => ((p x).site 44).val = r),
      pinSuffix (p x) ∈ fiber s4 40 r := by
    intro x hx
    obtain ⟨hxS, hxr⟩ := Finset.mem_filter.mp hx
    have hp : ((p x).site (4 + 40)).val =
        (((p x).site 4).val * 2 ^ 40 + encode 40 (read (p x) 4 40)) % 2049 := position (p x) 4 40
    rw [hs4 x hxS] at hp
    have h44 : ((p x).site (4 + 40)).val = r := hxr
    unfold fiber
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    show (s4 * 2 ^ 40 + encode 40 (pinSuffix (p x))) % 2049 = r
    rw [← h44, hp]
    rfl
  have hinj : Set.InjOn (fun x => pinSuffix (p x)) ↑(S.filter (fun x => ((p x).site 44).val = r)) := by
    intro x hx y hy hxy
    have hx' : x ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
    have hy' : y ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
    have hxy' : pinSuffix (p x) = pinSuffix (p y) := hxy
    by_contra hne
    have hdir : ∀ i, 4 ≤ i → i < 44 → (p x).dir i = (p y).dir i := by
      intro i h4 h44
      have h : (p x).dir (4 + (i - 4)) = (p y).dir (4 + (i - 4)) :=
        congrFun hxy' ⟨i - 4, by omega⟩
      rwa [show 4 + (i - 4) = i by omega] at h
    have hT : ∀ a ∈ ({x, y} : Finset X), ∀ b ∈ ({x, y} : Finset X),
        (blank : X → Unit) a = blank b ∧ ∀ i, 4 ≤ i → i < 44 → (p a).dir i = (p b).dir i := by
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact ⟨rfl, fun i _ _ => rfl⟩
      · exact ⟨rfl, fun i h4 h44 => hdir i h4 h44⟩
      · exact ⟨rfl, fun i h4 h44 => (hdir i h4 h44).symm⟩
      · exact ⟨rfl, fun i _ _ => rfl⟩
    have hsub : ({x, y} : Finset X) ⊆ S := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hx'
      · exact hy'
    have hc := hs {x, y} hsub hT
    rw [Finset.card_pair hne] at hc
    norm_num at hc
  exact (Finset.card_le_card_of_injOn (fun x => pinSuffix (p x)) hmap hinj).trans (fiberCap s4 40 r)

theorem pinned_site_cap_mul {X : Type} (p : X → Path) (S : Finset X)
    (hs : Sparse p (blank : X → Unit) S 4 ((2 : ℚ) ^ 40)) (s4 r : ℕ)
    (hs4 : ∀ x ∈ S, ((p x).site 4).val = s4) :
    (S.filter (fun x => ((p x).site 44).val = r)).card * 2048 ≤ 2 ^ 40 :=
  (Nat.mul_le_mul_right 2048 (pinned_site_cap p S hs s4 r hs4)).trans (by unfold ceiling; norm_num)

#print axioms pinned_site_cap
#print axioms pinned_site_cap_mul
end Short2755.Primary.RootGame.Alias29.Reentry
