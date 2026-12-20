import Uniform2754IncompleteTerminalExpansion
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
variable {s : Finset (Fin n)}

def allBranches (s : Finset (Fin n)) (e : Shape n) (z : GuardTile.Digit × (s → GuardTile.Digit)) :=
  ∀ b ∈ GuardTile.branches s e, Guard (fun i : s => GuardTile.endOf (GuardTile.tile (e.2 i.val) (b i)) (z.2 i))
    (GuardTile.endOf (GuardTile.start e.1) z.1)

theorem allBranchesLe (s : Finset (Fin n)) (e : Shape n) (b : s → Bool) (h : b ∈ GuardTile.branches s e) :
    probability (allBranches s e) ≤
      GuardTile.guardMass (GuardTile.start e.1) (fun i : s => GuardTile.tile (e.2 i.val) (b i)) := by
  rw [probability,avgProd]
  apply avgMono
  intro u
  exact probMono (P:=fun v => allBranches s e (u,v)) (Q:=fun v =>
    Guard (fun i : s => GuardTile.endOf (GuardTile.tile (e.2 i.val) (b i)) (v i)) (GuardTile.endOf (GuardTile.start e.1) u))
    (fun _ a => a b h)

theorem weightedGuard (c : s → Bool) (small : s.card ≤ 4) (C : ℚ) (nn : 0 ≤ C)
    (W : Shape n → ℚ) (pay : ∀ e ∈ group s c,
      W e ≤ (GuardTile.branches s e).card * ((1:ℚ)/4)^s.card * C) :
    ∑ e ∈ group s c, W e * (probability (allBranches s e) / 4) ≤
      (Partial.edges c).factorial * (_root_.Uniform2754.IncompleteRows.fee
        (Partial.heads c) (Partial.edges c) : ℚ) * C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (groupBound s c small) nn)
  rw [sum_mul]
  refine sum_le_sum fun e he => ?_
  have h := sum_le_sum (s:=GuardTile.branches s e) fun b hb =>
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (allBranchesLe s e b hb)
      (by norm_num : (0:ℚ) ≤ 4)) (by positivity : 0 ≤ ((1:ℚ)/4)^s.card)
  rw [sum_const,nsmul_eq_mul] at h
  refine le_trans (mul_le_mul_of_nonneg_right (pay e he)
    (div_nonneg (probNN _) (by norm_num))) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h nn)
  exact le_of_eq (by ring)

#print axioms weightedGuard
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
