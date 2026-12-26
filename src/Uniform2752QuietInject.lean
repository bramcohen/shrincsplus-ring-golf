import Uniform2752QuietSite
import Uniform2752QuietSilStart
import Alias29ContactsSparse

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): thirty-fifth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
"distinct quiet helpers have distinct unreduced prefixes, so their number is at most the number of silent prefixes").
Statement first. `tl_inj`: `tl x0 c t = tl y0 d t → x0 = y0 ∧ ∀ s < t, c s = d s`.
`count_sil`: `∑ r ∈ range 2049, cntSil z0 c u t r = ((range (u * 2^t)).filter (Sil z0 c t)).card`.
`inject_le`: for a family of paths `p : X → Path` with `Sparse p key S 0 (2^44)`, equal start and equal first `44`
directions forcing equality (`hext`) and equal start forcing equal key (`hkey`), starts below `u`, and every member off the
target start and silent at every step `s < 44` against `w`:
`S.card ≤ ∑ r ∈ range 2049, cntSil (w.site 0).val w.dir u 44 r`.
The hypotheses are jointly satisfiable (for example `S = ∅`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem toNat_inj (b b' : Bool) (h : b.toNat = b'.toNat) : b = b' := by
  cases b <;> cases b' <;> simp_all

theorem tl_inj (x0 y0 : ℕ) (c d : ℕ → Bool) :
    ∀ t, tl x0 c t = tl y0 d t → x0 = y0 ∧ ∀ s, s < t → c s = d s := by
  intro t
  induction t with
  | zero =>
    intro h
    exact ⟨h, fun s hs => absurd hs (Nat.not_lt_zero _)⟩
  | succ t ih =>
    intro h
    have h' : 2 * tl x0 c t + (c t).toNat = 2 * tl y0 d t + (d t).toNat := h
    have hb := toNat_le (c t)
    have hb' := toNat_le (d t)
    have e1 : tl x0 c t = tl y0 d t := by omega
    have e2 : (c t).toNat = (d t).toNat := by omega
    obtain ⟨h0, hd⟩ := ih e1
    refine ⟨h0, fun s hs => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h3 | h3
    · exact hd s h3
    · rw [h3]
      exact toNat_inj _ _ e2

theorem count_sil (z0 : ℕ) (c : ℕ → Bool) (u t : ℕ) :
    ∑ r ∈ range 2049, cntSil z0 c u t r = ((range (u * 2 ^ t)).filter (fun n => Sil z0 c t n)).card := by
  unfold cntSil
  rw [Finset.sum_comm, Finset.card_filter]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  by_cases hS : Sil z0 c t n
  · have hrw : ∀ r : ℕ, (if Sil z0 c t n ∧ dif n (tl z0 c t) = r then 1 else 0) =
        (if dif n (tl z0 c t) = r then 1 else 0) :=
      fun r => if_congr (and_iff_right hS) rfl rfl
    rw [Finset.sum_congr rfl (fun r _ => hrw r), Finset.sum_ite_eq,
      if_pos (Finset.mem_range.mpr (dif_lt _ _)), if_pos hS]
  · simp [hS]

theorem inject_le {X K : Type} [DecidableEq X] (p : X → Path) (key : X → K) (S : Finset X) (u : ℕ) (w : Path)
    (hs : Sparse p key S 0 ((2 : ℚ) ^ 44))
    (hkey : ∀ x y, (p x).site 0 = (p y).site 0 → key x = key y)
    (hext : ∀ x y, (p x).site 0 = (p y).site 0 → (∀ i, i < 44 → (p x).dir i = (p y).dir i) → x = y)
    (hlt : ∀ x ∈ S, ((p x).site 0).val < u)
    (hsil : ∀ x ∈ S, ((p x).site 0).val ≠ (w.site 0).val ∧ ∀ s, s < 44 → event (p x) w s = .silent) :
    S.card ≤ ∑ r ∈ range 2049, cntSil (w.site 0).val w.dir u 44 r := by
  rw [count_sil]
  refine Finset.card_le_card_of_injOn (fun x => tl ((p x).site 0).val (p x).dir 44) ?_ ?_
  · intro x hx
    have hx' : x ∈ S := hx
    rw [Finset.mem_coe]
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, (sil_tl (p x) w 44).mpr (hsil x hx')⟩
    obtain ⟨e, he, hT⟩ := tl_split ((p x).site 0).val (p x).dir 44
    have h1 : (((p x).site 0).val + 1) * 2 ^ 44 ≤ u * 2 ^ 44 := Nat.mul_le_mul_right _ (hlt x hx')
    have h2 : (((p x).site 0).val + 1) * 2 ^ 44 = ((p x).site 0).val * 2 ^ 44 + 2 ^ 44 := by
      rw [Nat.add_mul, Nat.one_mul]
    show tl ((p x).site 0).val (p x).dir 44 < u * 2 ^ 44
    omega
  · intro x hx y hy h
    have hx' : x ∈ S := hx
    have hy' : y ∈ S := hy
    have h' : tl ((p x).site 0).val (p x).dir 44 = tl ((p y).site 0).val (p y).dir 44 := h
    obtain ⟨h0, hd⟩ := tl_inj _ _ _ _ 44 h'
    have hsite : (p x).site 0 = (p y).site 0 := Fin.ext h0
    have hdir : ∀ i, i < 44 → (p x).dir i = (p y).dir i := hd
    by_contra hne
    have hk : key x = key y := hkey x y hsite
    have hT : ∀ a ∈ ({x, y} : Finset X), ∀ b ∈ ({x, y} : Finset X),
        key a = key b ∧ ∀ i, 0 ≤ i → i < 44 → (p a).dir i = (p b).dir i := by
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact ⟨rfl, fun i _ _ => rfl⟩
      · exact ⟨hk, fun i _ hi => hdir i hi⟩
      · exact ⟨hk.symm, fun i _ hi => (hdir i hi).symm⟩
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

#print axioms tl_inj
#print axioms count_sil
#print axioms inject_le
end Short2755.Primary.RootGame.Alias29.Reentry
