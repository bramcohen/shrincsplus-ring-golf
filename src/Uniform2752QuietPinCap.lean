import Alias29ContactsDraw
import Alias29ContactsSparse

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the fixed-pin row of the guard table of `docs/reduction/Uniform2754WorkerThreeQuiet.md` §3
("For a fixed pin the common time-four site and suffix injectivity give size ≤ P and at most ⌈P / 2049⌉ ≤ P / 2048 per site by
`fiberCap`", `P = 2^40`).
Statement first. `pinSuffix n p : Bits n` is `fun i => p.dir (4 + i)`; `pin_mem_fiber`, `pinned_site_cap_gen` are the general-`n` forms (`4 + n = 44`).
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
set_option maxRecDepth 4000

/-- The `n` directions after time `4`. -/
def pinSuffix (n : ℕ) (p : Path) : Bits n := fun i => p.dir (4 + i.val)

theorem pin_mem_fiber (p : Path) (n s4 r : ℕ) (h4 : (p.site 4).val = s4)
    (hr : (p.site (4 + n)).val = r) : pinSuffix n p ∈ fiber s4 n r := by
  have hp : (p.site (4 + n)).val = ((p.site 4).val * 2 ^ n + encode n (read p 4 n)) % 2049 :=
    position p 4 n
  rw [h4] at hp
  unfold fiber
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  show (s4 * 2 ^ n + encode n (pinSuffix n p)) % 2049 = r
  rw [← hr, hp]
  rfl

theorem pinned_site_cap_gen {X : Type} [DecidableEq X] (p : X → Path) (S : Finset X) (n : ℕ) (hn : 4 + n = 44)
    (hs : Sparse p (blank : X → Unit) S 4 ((2 : ℚ) ^ n)) (s4 r : ℕ)
    (hs4 : ∀ x ∈ S, ((p x).site 4).val = s4) :
    (S.filter (fun x => ((p x).site 44).val = r)).card ≤ ceiling (2 ^ n) := by
  have hmap : ∀ x ∈ S.filter (fun x => ((p x).site 44).val = r),
      pinSuffix n (p x) ∈ fiber s4 n r := by
    intro x hx
    obtain ⟨hxS, hxr⟩ := Finset.mem_filter.mp hx
    refine pin_mem_fiber (p x) n s4 r (hs4 x hxS) ?_
    rw [hn]
    exact hxr
  have hinj : Set.InjOn (fun x => pinSuffix n (p x)) ↑(S.filter (fun x => ((p x).site 44).val = r)) := by
    intro x hx y hy hxy
    have hx' : x ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
    have hy' : y ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
    have hxy' : pinSuffix n (p x) = pinSuffix n (p y) := hxy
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
    have h44 : 44 - 4 = n := by omega
    rw [h44] at hc
    have hpos : (0 : ℚ) < 2 ^ n := by positivity
    push_cast at hc
    linarith
  exact (Finset.card_le_card_of_injOn (fun x => pinSuffix n (p x)) hmap hinj).trans
    (fiberCap s4 n r)

theorem pinned_site_cap {X : Type} [DecidableEq X] (p : X → Path) (S : Finset X)
    (hs : Sparse p (blank : X → Unit) S 4 ((2 : ℚ) ^ 40)) (s4 r : ℕ)
    (hs4 : ∀ x ∈ S, ((p x).site 4).val = s4) :
    (S.filter (fun x => ((p x).site 44).val = r)).card ≤ ceiling (2 ^ 40) :=
  pinned_site_cap_gen p S 40 (by norm_num) hs s4 r hs4

theorem pinned_site_cap_mul {X : Type} [DecidableEq X] (p : X → Path) (S : Finset X)
    (hs : Sparse p (blank : X → Unit) S 4 ((2 : ℚ) ^ 40)) (s4 r : ℕ)
    (hs4 : ∀ x ∈ S, ((p x).site 4).val = s4) :
    (S.filter (fun x => ((p x).site 44).val = r)).card * 2048 ≤ 2 ^ 40 :=
  (Nat.mul_le_mul_right 2048 (pinned_site_cap p S hs s4 r hs4)).trans (by unfold ceiling; norm_num)

#print axioms pinned_site_cap
#print axioms pinned_site_cap_mul
end Short2755.Primary.RootGame.Alias29.Reentry
