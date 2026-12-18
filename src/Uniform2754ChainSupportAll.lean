import Uniform2754ChainSupportPages
import Uniform2754ChainSupportRows
import Uniform2754SmallPanelSweep

/-! Close the page support obligations by the live-coordinate invariant.
For an outcome o, the next k+y is k+t+l-o.b. The excluded tips give its
lower bound. At the three early transitions, the source occupancy and
the stronger exclusion for narrow widths handle the exceptional tags.
The last transition needs no tag. -/
namespace Uniform2754.ChainCompact.Coverage
open Uniform2754.Small Short2755.Primary.RootGame.Alias29.Reentry
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
set_option exponentiation.threshold 200000

/-- When the next k+y is one, the two narrow first-step rows force t+l=0.
For the wide first step and the second step, only a next x of zero needs
attention. Then the old y and o.b are zero, so the old k is positive
and again t+l=0. At a high endpoint the remaining old h pays for one
extra position in the depth-three test. -/
theorem preserve (u b : ℕ) (s : Mix.State) (t l : ℕ) (o : Mix.Outcome) (high : Bool)
    (root : b=0 → s.x+s.y=0) (first : b=1 → Live 1 s false)
    (second : b=2 → u≠64 → Live 2 s false)
    (size : s.k+(t+l) ≤ 8) (le : o.a+o.b ≤ s.k+(t+l)) (lt : o.b < s.k+(t+l))
    (narrow : b=1 → u≠64 → 0<t+l → o.b+1 < s.k+(t+l))
    (hi : high=true → 0<s.h-l) :
    Live (family u (b+1)) (Mix.next s t l o) high := by
  simp only [Live,Mix.next]
  refine ⟨by omega,by omega,?_,?_,?_,?_⟩
  · intro f
    have z : b=0 := by unfold family at f; split_ifs at f <;> omega
    have r := root z
    omega
  · intro f one
    have z : b=1 ∧ u≠64 := by unfold family at f; split_ifs at f <;> omega
    have e := (first z.1).2.2.1 rfl
    have a := narrow z.1 z.2
    omega
  · intro f one zero
    have z : b=1 := by unfold family at f; split_ifs at f <;> omega
    have live := (first z).1
    have e := (first z).2.2.1 rfl
    omega
  · intro f one zero
    have z : b=2 ∧ u≠64 := by unfold family at f; split_ifs at f <;> omega
    have live := (second z.1 z.2).1
    have e := (second z.1 z.2).2.2.2.1 rfl (by omega)
    split
    · rename_i active
      have pos := hi active
      omega
    · omega

theorem source_live (q u b : ℕ) (s : Mix.State) (hq : 2 ≤ q) (hq' : q ≤ 28)
    (hu : Width u) (hb : 1 ≤ b) (hb' : b ≤ 2)
    (hs : Page.support (Page.Dataset.store q u) q b s) : Live (family u b) s false := by
  have cnt := hs.2.1
  unfold Mix.count at cnt
  have w := hs.2.2.2.2.1 hb'
  apply (scanned (Page.Dataset.store q u) q u b s false (page_ok q u b hq hq' hu hb (by omega)) hq hb
    (by omega) (by simp)).mp
  exact (hs.2.2.2.2.2 (by omega)).1 (.inl w)

theorem successor (q u b : ℕ) (s : Mix.State)
    (hq : 2 ≤ q) (hq' : q ≤ 28) (hu : Width u) (hb : b < 11)
    (hs : Page.support (Page.Dataset.store q u) q b s)
    (t l r : ℕ) (hl : l ≤ s.h) (hd : Full.detailed q b s t l)
    (hr : r=0 ∨ ChainDetailed.marker r) (o : Mix.Outcome)
    (ho : o ∈ End.cells (s.k+(t+l)) (Page.Rows.blob (Packed.shape u b) s.k r (t+l))) :
    Page.support (Page.Dataset.store q u) q (b+1) (Mix.next s t l o) := by
  have edge := ((End.member ..).mp ho).1
  obtain ⟨size,hm,hc,_⟩ := hd
  have root := hs.2.2.1
  have h0 := hs.2.2.2.1
  have count : Mix.count (Mix.next s t l o) ≤ Page.cap q := by
    rw [Mix.next_count _ _ _ _ hl (by omega)]
    omega
  have early : b+1≤2 → (Mix.next s t l o).w=0 := by simp only [Mix.next]; omega
  refine ⟨?_,count,?_,?_,early,?_⟩
  · simp only [Mix.next]; omega
  · omega
  · simp only [Mix.next]; omega
  intro last
  obtain ⟨lt,n⟩ := outcome_bound _ _ _ _ (ChainDetailed.shapeRange hu hb).1 size hm hr o ho
  have first (e : b=1) : Live 1 s false := by
    subst b
    exact source_live q u 1 s hq hq' hu (by decide) (by decide) hs
  have second (e : b=2) (z : u≠64) : Live 2 s false := by
    subst b
    have e : family u 2 = 2 := by unfold family; split_ifs <;> omega
    rw [← e]
    exact source_live q u 2 s hq hq' hu (by decide) (by decide) hs
  have narrow (e : b=1) (z : u≠64) (pos : 0<t+l) : o.b+1 < s.k+(t+l) := by
    apply n _ pos
    subst b
    rcases hu with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
    · contradiction
  have tag (high : Bool) (w : high=true → 0<(Mix.next s t l o).w) :
      Page.present (Page.Dataset.store q u) q (b+1) (Mix.next s t l o) high := by
    unfold Mix.count at count
    apply (scanned (Page.Dataset.store q u) q u (b+1) (Mix.next s t l o) high
      (page_ok q u (b+1) hq hq' hu (by omega) (by omega)) hq (by omega)
      (by omega) (by intro ht; have := w ht; omega)).mpr
    exact preserve u b s t l o high root first second size edge lt narrow w
  exact ⟨fun _ => tag false (by simp),fun w => tag true (fun _ => w)⟩

end Uniform2754.ChainCompact.Coverage

namespace Uniform2754.Small.Panel
open ChainCompact

/-- Support holds for all three widths even for the later blocks whose
price checks are shared across widths. -/
theorem supported_width (q u b : ℕ) (hq : 2 ≤ q) (hq' : q ≤ 28)
    (hu : Short2755.Primary.RootGame.Alias29.Reentry.Width u) (hb : b < 11) :
    Supported q u b := by
  intro s hs t _ l hl hd
  have load (r : ℕ) (hr : r=0 ∨ ChainDetailed.marker r) :
      ChainDetailed.loaded Page.Rows.blob (Page.Dataset.store q u) q u b s t l r := by
    apply Full.loaded
    apply List.all_eq_true.mpr
    intro o ho
    exact decide_eq_true (Coverage.successor q u b s hq hq' hu hb hs t l r hl hd hr o ho)
  exact ⟨fun _ _ => load 0 (.inl rfl),fun _ r hr => load r (.inr hr),
    fun _ _ _ => load 1 (.inr (.inl rfl))⟩

theorem supported_all (q u b : ℕ) (std : Standard q u b) : Supported q u b :=
  supported_width q u b std.1 std.2.1 std.2.2.1 std.2.2.2.1

#print axioms supported_all
end Uniform2754.Small.Panel
