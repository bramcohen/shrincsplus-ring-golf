import Uniform2754HighSourceRates
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000

variable (k : Fin 3) {n i : ℕ} {w : Path} {p : Tapes (Fin n)}
    {height : ℕ} {xs : List (Cover.Mark (Fin n))}

def matchesAt (w : Path) (i : ℕ) (z : Cover.Mark (Fin n)) (x : Ticket) :=
  (siblingFrame w i).atSite z.i ((Event.path k x).site (i+1+z.i)) (1024+z.x)

/-- Probability of a specified first-use assignment within an incoming history.
The witness tape only certifies the assignment and its short separations.
The sampled bucket in the probability ranges over the entire history. -/
theorem assigned (e : Cover.Complete (siblingFrame w i) p (i+1) height xs) (hh : height≤11)
    (s : Finset (Fin n)) (z : Fin n → Cover.Mark (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ)
    (inner : Fin n) (H : Fin n → Ticket → Prop)
    (marks : ∀ a ∈ s, z a ∈ xs ∧ (z a).key=a)
    (valid : ∀ a ∈ s, 1≤r a ∧ r a ≤ i+1 ∧ -4≤d a ∧ d a≤4)
    (site : ∀ a ∈ s, (releaseFrame w i (r a)).atSite 0 (p.pos a (r a)) (d a))
    (unique : ∀ a ∈ s, r a=i+1 → d a=1 → a=inner)
    (bounds : ∀ a ∈ s, i+1+(z a).i≤44)
    (stable : ∀ a ∈ s, stableUntil k (r a) (i+1+(z a).i) (H a)) :
    probability (fun b : Bucket n => history H b ∧ ∀ a ∈ s, matchesAt k w i (z a) (b a)) ≤
      probability (history H) * (((∏ a ∈ s, baseFee (i+1) (r a) * priorFee (d a) : ℕ) : ℚ) *
        (if 11≤xs.length then 2 else 1) / 2048^s.card) := by
  let P := fun a => matchesAt k w i (z a)
  let raw := fun a => (2:ℚ)^(11-(i+1-r a+(z a).i))/2048
  have hit (a : Fin n) (ha : a∈s) :
      probability (fun x => H a x ∧ P a x) ≤ probability (H a) * raw a := by
    have hm := (Cover.Band.Trail.after _ e _ (marks a ha).1).1.2.2.2
    have le := (valid a ha).2.1
    have m := releasedPoint k (r:=r a) (bounds a ha)
      (p.pos (z a).key (i+1+(z a).i)) (H a) (stable a ha)
    rw [show i+1+(z a).i-r a=i+1-r a+(z a).i by omega] at m
    exact le_trans (probMono (fun _ h => ⟨h.1,samePoint h.2 hm⟩)) m
  refine le_trans ?_ ((historyHit s s (Subset.refl _) H P raw hit).trans ?_)
  · apply probMono
    exact fun b h => ⟨h.1, fun a ha => mem_filter.mpr ⟨ha,h.2 a ha⟩⟩
  apply mul_le_mul_of_nonneg_left _ (probNN _)
  simp only [raw,prod_div_distrib,prod_const]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have g := once e hh s z r d inner marks valid site unique
  exact_mod_cast g
#print axioms assigned
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
