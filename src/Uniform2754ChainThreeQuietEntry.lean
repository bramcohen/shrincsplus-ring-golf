import Uniform2754ChainThreeQuietPaths
import Uniform2754ChainThreeAssign
import Uniform2754ChainThreeNamedQuiet

/-!
New module (no old counterpart). Item (5), project part: `Named.Quiet` for the far and middle
named labels of the entry pools (`docs/reduction/ThreeQuiet2752.md`, "Which trial supplies the
paths" and "Far and middle"). These are cost accounting lemmas for the revised credit chain.

* `playSite`, `goalSite`, `goalDir`, `inGroupMove`: the shift transport. `rotate` changes only
  the two end taps, so sites agree through 44 and directions below 44 (`swapSite`, `swapBit`).
  The target origin is unchanged for `B ≤ 44` (`swapBack`). A landing `inGroup` at date `d` with
  `d+1+a ≤ 44` therefore moves to the shifted path and the shifted target.
* `farLand`, `middleLand`: a seed in the support of `farGuide` (grade `far s`, offset `0`) or of
  `middleGuide` (grade `1`, offset `1`) lands in the group at `j`
  (`Journey.land`, `normalizedMark`).
* `farMiddle G`: the far and middle named labels `(G 0).succ`, `(G 1).succ`. `assignFar`,
  `assignMiddle`: `assign` gives them `farGuide` and `middleGuide`.
* `entryQuiet`: for the entry pool `entry j s hj G k u p lit m` and any `Nm ⊆ farMiddle G`,
  `Named.Quiet` holds at `alignedStart j`, and at `alignedStart j + 4` when `remaining j = 0`
  (`Grant.landQuiet`). The proof uses only the support condition `x ∈ piFinset (seeds t)` of the
  trial, at target `goal 0`.

Not covered here: the near label `(G 2).succ`. ThreeQuiet2752 ("Encoded near") shows that main's
endpoint guide does not make it quiet, since its marker offset is the full size. It needs the
encoded image of ThreeGridChanges §2, which gives `Released a w (j+1) 1`. `Grant.releasedQuiet`
is the path lemma for that case. The guide itself is not on main.

Hypotheses: `hj : j ≤ 27`, `Nm ⊆ farMiddle G`. They are satisfiable (`Nm = farMiddle G`).
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}

namespace Project

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins.Account Coins.Account.CarrierEncode Paired
open Coins CarrierEvent CarrierEncode.OwnerCode
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix

theorem playSite (x : Seed) (c : Coins.Pair) {d : ℕ} (h : d ≤ 44) :
    (play (rotate x c)).site d = (play x).site d :=
  swapSite x.2 c x.1 h

theorem goalSite {B d : ℕ} (t : Directions) (c : Coins.Pair) (hB : B ≤ 44) (h : d ≤ 44) :
    (goal B (swapEnds t c)).site d = (goal B t).site d := by
  unfold goal
  change Coins.motion (swapEnds t c) (Coins.backward (swapEnds t c) B (siteAt 0)) d =
    Coins.motion t (Coins.backward t B (siteAt 0)) d
  rw [swapBack t c _ hB]
  exact swapSite t c _ h

theorem goalDir {B d : ℕ} (t : Directions) (c : Coins.Pair) (h : d < 44) :
    (goal B (swapEnds t c)).dir d = (goal B t).dir d :=
  swapBit t c h

theorem inGroupMove {a a' w w' : Contacts.Path} {i J g m : ℕ}
    (ha : a'.site (i+1+g) = a.site (i+1+g)) (hs : w'.site i = w.site i) (hd : w'.dir i = w.dir i)
    (h : inGroup a w i J g m) : inGroup a' w' i J g m := by
  obtain ⟨x,o,e⟩ := h
  refine ⟨x,o,?_⟩
  rw [ha,e]
  unfold Partial.frame Sibling
  rw [hs,hd]

/-- The landing on the shifted path and the shifted target. -/
theorem shiftLand {B : ℕ} (hB : B ≤ 44) {x : Seed} {c c' : Coins.Pair} {t : Directions} {i g m : ℕ}
    (hi : i+1+g ≤ 44) (h : inGroup (play x) (goal B t) i 8 g m) :
    inGroup (play (rotate x c)) (goal B (swapEnds t c')) i 8 g m :=
  inGroupMove (playSite x c hi) (goalSite t c' hB (by omega)) (goalDir t c' (by omega)) h

variable {hj : j.val ≤ 27}

theorem farOption (s : Fin 3) :
    (0:ℤ) ∈ options 8 (Ordinary2754.Triple.far s)
      (Flex.Wide.Repair.width (Ordinary2754.Triple.far s)) := by
  have l : Ordinary2754.Triple.far s ≤ 1 := by unfold Ordinary2754.Triple.far;split <;> omega
  generalize Ordinary2754.Triple.far s = a at l ⊢
  interval_cases a <;> decide +kernel

theorem farLand (hj : j.val ≤ 27) {u : Fin 64} {t : Directions} {x : Seed}
    (hx : x ∈ (farGuide j s hj k u).support t) :
    inGroup (play x) (goal 0 t) j.val 8 (Ordinary2754.Triple.far s)
      (Flex.Wide.Repair.width (Ordinary2754.Triple.far s)) := by
  refine ⟨0,farOption s,?_⟩
  rw [(rootHit (farTime hj s) k u
    (markLocation k u j.isLt (Ordinary2754.Triple.far s) 0)).land t x hx]
  exact normalizedMark k u j.isLt _ 0 t

theorem middleLand (hj : j.val ≤ 27) {u : Fin 64} {t : Directions} {x : Seed}
    (hx : x ∈ (middleGuide j hj k u).support t) :
    inGroup (play x) (goal 0 t) j.val 8 1 (Flex.Wide.Repair.width 1) := by
  refine ⟨1,by decide +kernel,?_⟩
  rw [(rootHit (by omega : j.val+1+1 ≤ 44) k u (markLocation k u j.isLt 1 1)).land t x hx]
  exact normalizedMark k u j.isLt 1 1 t

/-- The far and middle named labels. -/
def farMiddle (G : Fin 3 ↪ Fin n) : Finset (Fin (n+1)) := {(G 0).succ,(G 1).succ}

theorem assignFar (G : Fin 3 ↪ Fin n) (u : Fin 64) (p : Atom n) (lit : Fin (n+1) → Bool) :
    assign j s hj G k u p lit (G 0).succ = farGuide j s hj k u := by
  simp only [assign,Fin.cases_succ,if_pos]

theorem assignMiddle (G : Fin 3 ↪ Fin n) (u : Fin 64) (p : Atom n) (lit : Fin (n+1) → Bool) :
    assign j s hj G k u p lit (G 1).succ = middleGuide j hj k u := by
  have ne : G 1 ≠ G 0 := fun e => absurd (G.injective e) (by decide)
  simp only [assign,Fin.cases_succ,if_neg ne,if_pos]

/-- Every far or middle named label of an entry pool lands in its group at `j`. -/
theorem namedLand (hj : j.val ≤ 27) (G : Fin 3 ↪ Fin n) (u : Fin 64) (p : Atom n)
    (lit : Fin (n+1) → Bool) (m : ℕ → Demand (n+1)) {i : Fin (n+1)} (hi : i ∈ farMiddle G)
    {t : Directions} {x : Seed} (hx : x ∈ (entry j s hj G k u p lit m).seeds t i) :
    ∃ g ≤ 7, j.val+1+g ≤ 44 ∧
      inGroup (play x) (goal 0 t) j.val 8 g (Flex.Wide.Repair.width g) := by
  change x ∈ (assign j s hj G k u p lit i).support t at hx
  rcases mem_insert.mp hi with e|e
  · subst e
    rw [assignFar] at hx
    have l : Ordinary2754.Triple.far s ≤ 1 := by unfold Ordinary2754.Triple.far;split <;> omega
    exact ⟨_,by omega,farTime hj s,farLand hj hx⟩
  rw [mem_singleton] at e
  subst e
  rw [assignMiddle] at hx
  exact ⟨1,by omega,by omega,middleLand hj hx⟩

/-- **entryQuiet**: the far and middle named labels of an entry pool are quiet at the aligned
start, and four later when `remaining j = 0`. -/
theorem entryQuiet (hj : j.val ≤ 27) (G : Fin 3 ↪ Fin n) (u : Fin 64) (p : Atom n)
    (lit : Fin (n+1) → Bool) (m : ℕ → Demand (n+1)) {Nm : Finset (Fin (n+1))}
    (hN : Nm ⊆ farMiddle G) (q f : ℕ) (bs : List ℕ) (gg : ℕ) (M : Policies)
    (H : Fin (n+1) → Bool) (C : Directions → Fin (n+1) → Coins.Account) :
    Named.Quiet (alignedStart j) 0 q f bs gg M H (entry j s hj G k u p lit m).seeds C Nm
        (alignedStart j) ∧
      (remaining j = 0 → Named.Quiet (alignedStart j) 0 q f bs gg M H
        (entry j s hj G k u p lit m).seeds C Nm (alignedStart j + 4)) := by
  have one (t : Directions) (b : Bonus (n+1)) (x : Fin (n+1) → Seed)
      (hx : x ∈ Fintype.piFinset ((entry j s hj G k u p lit m).seeds t)) (i : Fin (n+1))
      (hi : i ∈ Nm) :
      ¬Coins.Account.near (play (shifts b x i)) (goal 0 (Coins.shift b t)) (alignedStart j) ∧
        (remaining j = 0 → ¬Coins.Account.near (play (shifts b x i))
          (goal 0 (Coins.shift b t)) (alignedStart j + 4)) := by
    obtain ⟨g,hg,hi44,l⟩ := namedLand hj G u p lit m (hN hi) (Fintype.mem_piFinset.mp hx i)
    have l' : inGroup (play (rotate (x i) (fstBits (b.2 i)))) (goal 0 (swapEnds t (fstBits b.1)))
        j.val 8 g (Flex.Wide.Repair.width g) := shiftLand (by norm_num) hi44 l
    exact landQuiet hj hg l'
  refine ⟨fun T K v t tr _ hx _ _ _ i hi => (one t tr.2.1 tr.2.2 hx i hi).1,
    fun r T K v t tr _ hx _ _ _ i hi => (one t tr.2.1 tr.2.2 hx i hi).2 r⟩

#print axioms goalSite
#print axioms shiftLand
#print axioms farLand
#print axioms middleLand
#print axioms namedLand
#print axioms entryQuiet

end Project
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
