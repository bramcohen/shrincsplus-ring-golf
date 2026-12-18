import Uniform2754HighSourceFibre
import Uniform2754MarkerWide
-- amine-s1, CH37. DRAFT, UNTESTED (not built). Census alias rates as conditional rates for ONE helper ticket y against a FIXED target.
-- The target enters only through the finite site set S (the sibling / alias sites of its path that day), so the probability is over y alone.
-- `rateAfter n = ceiling (2^n) / 2^n` with the library's `ceiling len = (len+2048)/2049`.  Proved here: rateAfter_small, rateAfter_floor,
-- aliasAfter (from `pointCountFib`, all n), aliasMemory, aliasTagged (from aliasAfter and `probUnion`).  aliasWide from Brandt's pointWide (Uniform2754MarkerWide.lean, d1high a733f5ce): needs that file on the build path.
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

/-- Largest fibre fraction of the map (n free bits) -> (site mod 2049): ceiling (2^n) / 2^n.  = 2^-n for n <= 11 and <= 2^-11 beyond. -/
def rateAfter (n : ℕ) : ℚ := (ceiling (2^n) : ℚ)/2^n
/-- Same with a uniform start among `width k` sites: ceiling (width k * 2^t) / (width k * 2^t) (Brandt's pointWide rate). -/
def rateWide (k : Fin 3) (t : ℕ) : ℚ :=
  (ceiling (Event.width k * 2^t) : ℚ)/((Event.width k * 2^t : ℕ) : ℚ)

theorem rateAfter_small {n : ℕ} (h : n ≤ 11) : rateAfter n = 1/2^n := by
  have a : 2^n ≤ 2^11 := Nat.pow_le_pow_right (by norm_num) h
  have b : 1 ≤ 2^n := Nat.one_le_two_pow
  have c : ceiling (2^n) = 1 := by
    unfold ceiling
    norm_num at a
    omega
  unfold rateAfter
  rw [c]
  norm_num

theorem rateAfter_floor {n : ℕ} (h : 11 ≤ n) : rateAfter n ≤ 1/2^11 := by
  have e : 2^n = 2^(n-11) * 2048 := by
    rw [show (2048:ℕ) = 2^11 by norm_num,← pow_add]
    congr 1
    omega
  have m : 1 ≤ 2^(n-11) := Nat.one_le_two_pow
  have c : ceiling (2^n) ≤ 2^(n-11) := by
    unfold ceiling
    rw [e]
    omega
  have c' : (ceiling (2^n) : ℚ) ≤ 2^(n-11) := by exact_mod_cast c
  unfold rateAfter
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e' : (2:ℚ)^n = 2^(n-11) * 2^11 := by
    rw [← pow_add]
    congr 1
    omega
  rw [e']
  have p : (0:ℚ) ≤ 2^11 := by positivity
  nlinarith

/-- (B1) background rate, nothing known about the helper: the helper is at one of the sites of S on day t.  From Brandt's `pointWide` (unconditional) and the union bound. -/
theorem aliasWide (k : Fin 3) {t : ℕ} (v : t ≤ 46) (S : Finset Site) :
    probability (fun y : Ticket => (Event.path k y).site t ∈ S) ≤ S.card * rateWide k t := by
  calc probability (fun y : Ticket => (Event.path k y).site t ∈ S)
      ≤ probability (fun y : Ticket => ∃ s ∈ S, (Event.path k y).site t = s) :=
        probMono fun y hy => ⟨_,hy,rfl⟩
    _ ≤ ∑ s ∈ S, probability (fun y : Ticket => (Event.path k y).site t = s) :=
        probUnion S (fun s y => (Event.path k y).site t = s)
    _ ≤ ∑ s ∈ S, rateWide k t :=
        sum_le_sum fun s _ =>
          _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.pointWide k v s
    _ = S.card * rateWide k t := by
        rw [sum_const,nsmul_eq_mul]

/-- (B2) rate conditional on the helper's own history up to date r (owner, ranks, directions before r: `Exposed`):
the n = t-r bits after r are fresh.  Generalises `pointAfter` (2^-min 11 (t-r), one site) to every n. -/
theorem aliasAfter {k : Fin 3} {r t : ℕ} {H : Ticket → Prop} (h : Exposed k r H) (u : r ≤ t) (v : t ≤ 46)
    (S : Finset Site) :
    probability (fun y : Ticket => H y ∧ (Event.path k y).site t ∈ S) ≤
      probability H * (S.card * rateAfter (t-r)) := by
  calc probability (fun y : Ticket => H y ∧ (Event.path k y).site t ∈ S)
      ≤ probability (fun y : Ticket => ∃ s ∈ S, H y ∧ (Event.path k y).site t = s) :=
        probMono fun y hy => ⟨_,hy.2,hy.1,rfl⟩
    _ ≤ ∑ s ∈ S, probability (fun y : Ticket => H y ∧ (Event.path k y).site t = s) :=
        probUnion S (fun s y => H y ∧ (Event.path k y).site t = s)
    _ ≤ ∑ s ∈ S, probability H * rateAfter (t-r) :=
        sum_le_sum fun s _ => pointAfterFib h u v s
    _ = probability H * (S.card * rateAfter (t-r)) := by
        rw [sum_const,nsmul_eq_mul]
        ring

/-- (B3) memory: a helper known to be at site s0 on date s is at one of S on date t >= s with rate S.card * rateAfter (t-s).
For t-s = 9 this is 2^-9 = 4 f (the Monte Carlo's value after a release); the factor 2 of the census (prem = 2) is |S| = 2 (offsets 1024, 1025). -/
theorem aliasMemory (k : Fin 3) {s t : ℕ} (u : s ≤ t) (v : t ≤ 46) (s0 : Site) (S : Finset Site) :
    probability (fun y : Ticket => (Event.path k y).site s = s0 ∧ (Event.path k y).site t ∈ S) ≤
      probability (fun y : Ticket => (Event.path k y).site s = s0) * (S.card * rateAfter (t-s)) :=
  aliasAfter (exposedSite k (u.trans v) s0) u v S

/-- (B4) the census dominance shape: a state tagged by RELEASE DATE (no uniform per-day bound exists, the rate depends on the age t - s).
A helper tagged `s` (history `H s`, `Exposed k s`) contributes `|S| * rateAfter (t - s)` at date `t >= s`; a census state is a mixture over tags. -/
theorem aliasTagged (k : Fin 3) {t : ℕ} (v : t ≤ 46) (S : Finset Site) (R : Finset ℕ)
    (H : ℕ → Ticket → Prop) (hH : ∀ s ∈ R, Exposed k s (H s)) (hs : ∀ s ∈ R, s ≤ t) :
    probability (fun y : Ticket => (∃ s ∈ R, H s y) ∧ (Event.path k y).site t ∈ S) ≤
      ∑ s ∈ R, probability (H s) * (S.card * rateAfter (t-s)) := by
  calc probability (fun y : Ticket => (∃ s ∈ R, H s y) ∧ (Event.path k y).site t ∈ S)
      ≤ probability (fun y : Ticket => ∃ s ∈ R, H s y ∧ (Event.path k y).site t ∈ S) :=
        probMono fun y hy => by
          obtain ⟨⟨s,hs',hy1⟩,hy2⟩ := hy
          exact ⟨s,hs',hy1,hy2⟩
    _ ≤ ∑ s ∈ R, probability (fun y : Ticket => H s y ∧ (Event.path k y).site t ∈ S) :=
        probUnion R (fun s y => H s y ∧ (Event.path k y).site t ∈ S)
    _ ≤ ∑ s ∈ R, probability (H s) * (S.card * rateAfter (t-s)) :=
        sum_le_sum fun s hs' => aliasAfter (hH s hs') (hs s hs') v S

/-- The age rate is the only thing the census needs from the tags. -/
def ageRate (s t : ℕ) : ℚ := rateAfter (t-s)

#print axioms rateAfter_small
#print axioms rateAfter_floor
#print axioms aliasAfter
#print axioms aliasMemory
#print axioms aliasTagged
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
