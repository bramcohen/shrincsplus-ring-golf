import Uniform2754ChainLateProofMoment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open Cover Finset Contacts Batch Paired Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

/-! Moment theorem over role splits (UNTESTED). Requested by danieljperry-c1 through primary.
`G m c kk` counts size-`m` templates with `c` marker roles and `kk` prefix roles, `F x kk` is the
degree-`kk` prefix moment of ticket `x`. Route: `afterLeaf` with the role-split payment, then
`meanSum` three times and the cap `upper` termwise, as `moment` does, with no `n <= 28` bound. -/

variable {k : Fin 3} {n j h : ℕ} {A : Ticket → Bucket n → Prop}

def roleBill (n j : ℕ) (S : Finset ℕ) (G : ℕ → ℕ → ℕ → ℚ) (M : ℕ → ℚ) : ℚ :=
  (∑ m ∈ S, ∑ c ∈ range 3, ∑ kk ∈ range (n+1), G m c kk * M kk / 1024^c) * leafFactor n (j+1)

theorem avgRole (S : Finset ℕ) (G : ℕ → ℕ → ℕ → ℚ) (F : Ticket → ℕ → ℚ) :
    avg (fun x => ∑ m ∈ S, ∑ c ∈ range 3, ∑ kk ∈ range (n+1), G m c kk * F x kk / 1024^c) =
      ∑ m ∈ S, ∑ c ∈ range 3, ∑ kk ∈ range (n+1),
        G m c kk * avg (fun x => F x kk) / 1024^c := by
  rw [meanSum]
  refine sum_congr rfl fun m _ => ?_
  rw [meanSum]
  refine sum_congr rfl fun c _ => ?_
  rw [meanSum]
  refine sum_congr rfl fun kk _ => ?_
  simp only [avg, ← Finset.sum_div, ← Finset.mul_sum]
  ring

theorem momentRoles (hj : j < 46) (hh : h ≤ 11) (c : Fin 9)
    (seen : ∀ b, Exposed k (j+1) (fun x => A x b))
    (needed : ∀ b x, completeClass j h hh c k n b x → A x b)
    (G : ℕ → ℕ → ℕ → ℚ) (Gnn : ∀ m c kk, 0 ≤ G m c kk)
    (F : Ticket → ℕ → ℚ) (M : ℕ → ℚ)
    (pay : ∀ x m, m ∈ sizes n h c → probability (bySize k x j h m (A x)) ≤
      ∑ c' ∈ range 3, ∑ kk ∈ range (n+1), G m c' kk * F x kk / 1024^c')
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => F x d) ≤ M d) :
    occurrenceCost (completeClass j h hh c) k n ≤ roleBill n j (sizes n h c) G M := by
  refine (afterLeaf hj hh c seen needed
    (fun x m => ∑ c' ∈ range 3, ∑ kk ∈ range (n+1), G m c' kk * F x kk / 1024^c') pay).trans ?_
  rw [roleBill, ← mul_assoc, avgRole]
  apply mul_le_mul_of_nonneg_right _ (by unfold leafFactor; positivity)
  rw [mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun c' _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun kk hkk => ?_
  have hu := upper kk (Nat.lt_succ_iff.mp (mem_range.mp hkk))
  have hg : 0 ≤ G m c' kk / 1024 ^ c' := div_nonneg (Gnn m c' kk) (by positivity)
  calc Load.unitCap k * (G m c' kk * avg (fun x => F x kk) / 1024 ^ c')
      = G m c' kk / 1024 ^ c' * (Load.unitCap k * avg (fun x => F x kk)) := by ring
    _ ≤ G m c' kk / 1024 ^ c' * M kk := mul_le_mul_of_nonneg_left hu hg
    _ = G m c' kk * M kk / 1024 ^ c' := by ring

#print axioms momentRoles
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
