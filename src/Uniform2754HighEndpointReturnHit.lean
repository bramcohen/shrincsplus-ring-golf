import Uniform2754ChainLateProofLastPoints
/-! Per-key return charge in the form the transfer chain uses: for a key whose head mark z₁
is already matched by its ticket, the ticket also matching a later mark z₂ of the same key
costs a further 2^-min(11, z₂.i - z₁.i), given any history H exposed before the head's level.
This is returnPin with matchesAt in place of a fixed site. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section

theorem secondHit (k : Fin 3) {n i r : ℕ} (w : Path) (z₁ z₂ : Cover.Mark (Fin n))
    {H : Ticket → Prop} (h : Exposed k r H) (hr : r ≤ i+1+z₁.i) (l : z₁.i ≤ z₂.i)
    (v : i+1+z₂.i ≤ 46) :
    probability (fun y => (H y ∧ matchesAt k w i z₁ y) ∧ matchesAt k w i z₂ y) ≤
      probability (fun y => H y ∧ matchesAt k w i z₁ y) * (1/2^(min 11 (z₂.i - z₁.i))) := by
  have ex : Exposed k (i+1+z₁.i) (fun y => H y ∧ matchesAt k w i z₁ y) := by
    refine (h.later hr).both ?_
    intro a ha m x b e
    unfold matchesAt at *
    rw [Wide.start k x a b ha (by omega)]
    exact e
  by_cases hx : ∃ y, matchesAt k w i z₂ y
  · obtain ⟨y,m⟩ := hx
    have b := pointAfter ex (by omega) v ((Event.path k y).site (i+1+z₂.i))
    rw [show i+1+z₂.i-(i+1+z₁.i) = z₂.i-z₁.i by omega] at b
    exact (probMono (Q:=fun a => (H a ∧ matchesAt k w i z₁ a) ∧
        (Event.path k a).site (i+1+z₂.i)=(Event.path k y).site (i+1+z₂.i))
      (fun _ q => ⟨q.1,samePoint q.2 m⟩)).trans b
  apply le_trans _ (mul_nonneg (probNN _) (by positivity))
  simp [probability,Masks.ind,not_exists.mp hx,avg]
#print axioms secondHit

/-- All returns at once: on top of any history with every head matched, the returning keys'
second marks cost the product of their per-key pins. -/
theorem returnLift (k : Fin 3) {n i : ℕ} (w : Path) (H : Fin n → Ticket → Prop)
    (T S : Finset (Fin n)) (hS : S ⊆ T) (z z₂ : Fin n → Cover.Mark (Fin n))
    (exp : ∀ a ∈ S, ∃ r, r ≤ i+1+(z a).i ∧ Exposed k r (H a))
    (l : ∀ a ∈ S, (z a).i ≤ (z₂ a).i) (v : ∀ a ∈ S, i+1+(z₂ a).i ≤ 46) :
    probability (fun b : Bucket n => (history H b ∧ ∀ a ∈ T, matchesAt k w i (z a) (b a)) ∧
        ∀ a ∈ S, matchesAt k w i (z₂ a) (b a)) ≤
      probability (fun b : Bucket n => history H b ∧ ∀ a ∈ T, matchesAt k w i (z a) (b a)) *
        ∏ a ∈ S, (1/2^(min 11 ((z₂ a).i - (z a).i)) : ℚ) := by
  let P := fun a => matchesAt k w i (z a)
  let Q := fun a => matchesAt k w i (z₂ a)
  let G := includeHits H P T
  have e : history G = (fun b : Bucket n => history H b ∧ ∀ a ∈ T, P a (b a)) := included H P T
  rw [show (fun b : Bucket n => history H b ∧ ∀ a ∈ T, matchesAt k w i (z a) (b a)) = history G
    from e.symm]
  have hit (a : Fin n) (ha : a ∈ S) : probability (fun y => G a y ∧ Q a y) ≤
      probability (G a) * (1/2^(min 11 ((z₂ a).i - (z a).i))) := by
    have g : G a = fun y => H a y ∧ matchesAt k w i (z a) y := by
      funext y
      simp only [G,includeHits,P,hS ha,true_implies]
    rw [g]
    obtain ⟨r,hr,ex⟩ := exp a ha
    exact secondHit k w (z a) (z₂ a) ex hr (l a ha) (v a ha)
  refine le_trans ?_ (historyHit S S (Subset.refl _) G Q _ hit)
  apply probMono
  exact fun b h => ⟨by rw [e]; exact h.1,fun a ha => mem_filter.mpr ⟨ha,h.2 a ha⟩⟩
#print axioms returnLift
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
