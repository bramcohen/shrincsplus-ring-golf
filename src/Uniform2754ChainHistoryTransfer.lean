import Uniform2754ChainHistoryProfile
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
open Contacts Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

section
variable {X : Type} (p : X → Path) {w : Path} {S T : Finset X} {M : ℚ} {r : Choice}
theorem transfer {b a i : ℕ} {rad : ℕ} (ok : rad=1 ∨ rad=2)
    (old : Sparse p blank S (4*a+i+1) M) (sub : T ⊆ S) (hi : i < 4)
    (hb : b < 11) (past : a < b)
    (release : ∀ x ∈ S, Released (p x) w (4*a+i+1) rad)
    (same : ∀ x ∈ S, ∀ y ∈ S, (p x).site (4*a+i+1)=(p y).site (4*a+i+1))
    (ne : T.Nonempty) (h : r.shape.toll=1) (models : ∀ x ∈ T, Choice.Matches (p x) w (4*b) r) :
    Sparse p blank T (4*b+r.shape.finalBit)
      (M * ((fee (b-a) i rad r.shape.first : ℚ) / 4096 : ℚ) *
        (r.shape.atom 1).copies/16) := by
  obtain ⟨x,hx⟩ := ne
  have valid := Choice.valid (models x hx)
  have d : r.shape ≠ .dark := by intro eq;rw [eq] at h;contradiction
  have q := Run.span valid d
  let n := 4*b+r.shape.first-(4*a+i+1)
  have time : 4*a+i+1+n=4*b+r.shape.first := by unfold n;omega
  let z := r.site w (4*b)
  let F := fiber ((p x).site (4*a+i+1)).val n z.val
  have m := sparseStep p (fun y => read (p y) (4*a+i+1) n) F old sub models
    (by omega) time (by omega) (by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have v := position (p y) (4*a+i+1) n
      rw [time,same y (sub hy) x (sub hx),(Choice.need (models y hy) h).2] at v
      exact v.symm) (fun _ _ _ _ e => ⟨rfl,e⟩)
  apply sparseMono p m (Finset.Subset.refl _)
  refine scale valid d time (sparseNonneg p old) ?_ rfl
  have u := (Choice.need (models x hx) h).1
  rw [← time] at u
  have c := (contact (release x (sub hx)) ok u hi
    (show r.shape.first < 4 by omega) (age:=b-a) (by omega)).2
  have k := (Nat.mul_le_mul_right 4096 (show F.card ≤ ceiling (2^n) from fiberCap ..)).trans c
  rw [h,pow_succ,div_mul_eq_mul_div,le_div_iff₀ (by norm_num),mul_comm _ (2:ℚ)]
  exact_mod_cast k

end

variable {X : Type} {u b : ℕ} {p : X → Path} {key : X → Fin u} {w : Path}
  {S T : Finset X} {M : ℚ} {g : Status} {r : Choice}

theorem update (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ x ∈ S, ((p x).site 0).val < u) (hb : b < 11)
    (old : History p key w S b M g) (og : ordinary g) (sub : T ⊆ S) (ne : T.Nonempty)
    (m : ∀ x ∈ T, Choice.Matches (p x) w (4*b) r) :
    History p key w T (b+1) (M*price g u b r) (g.after b r true) := by
  have prior := (advance hu hw hp hb old sub ne m true (allPaid _)).2
  by_cases d : r.shape=.dark
  · simpa only [cost,price,if_pos d] using prior
  cases g with
  | centered => simpa [price,cost,d,Status.rate,rateAt,prepaid] using prior
  | pending => simpa [price,cost,d,Status.rate,rateAt,prepaid] using prior
  | released a i rad mark =>
    obtain ⟨x,hx⟩ := ne
    obtain ⟨o,rfl⟩ := og
    obtain ⟨s,l,h,_,k,j⟩ := old.2
    have ss : Sparse p blank S (4*a+i+1) M := by simpa [prepaid] using s
    have e := (current w b (m x hx).1).1.symm.trans (old.1 x (sub hx))
    rw [←Choice.outset (m x hx)] at e
    have t := incomingRuns d (mt e.mp Bool.false_ne_true)
    have bnd := transfer p o ss sub h hb l k j ⟨x,hx⟩ t m
    have debt := debit p key w T b _ (g:=.released a i rad true) (Choice.valid (m x hx)) d (allPaid _) bnd m
    simpa [price,d,rateAt,prepaid,mul_assoc,div_eq_mul_inv] using debt

theorem preserve (og : ordinary g) (b : ℕ) (r : Run) :
    ordinary (g.after b (.plain r) true) := by
  unfold Status.after
  split
  · exact og
  split
  · trivial
  cases h : r.wide <;> simp [ordinary,Choice.radius,h]

#print axioms update
#print axioms preserve
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
