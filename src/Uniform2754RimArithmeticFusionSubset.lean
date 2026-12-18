import Uniform2754RimArithmeticFusionStage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
set_option maxHeartbeats 1500000

def expand (R : Rows) : Pool.Hist (Cut × ℕ) :=
  R.flatMap fun z => z.2.map fun t => ((z.1,t.1),t.2)

def includes (S R : Rows) := R.all fun z => S.any fun y => y.1 == z.1

theorem subset_ok {n w A : ℕ} {S R : Rows} {P : Shelf} {T : Moments}
    (ok : ∀ z ∈ S, ∀ j ≤ n, Valid (2^w) n (fun i => T z.1 i j) (P z.1 j))
    (sub : includes S R = true) (eg : Pool.grouped (expand R) = R) (b : ℕ) (hb : b ≤ n) :
    Valid (2^w) n (fun i => Adaptive.message (expand R) A T i b) (weights A R b P) := by
  simp only [←message_eq,Pool.merge,eg,weights]
  apply total_ok
  intro z hz
  obtain ⟨y,hy,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp sub z hz)
  have e : y.1 = z.1 := beq_iff_eq.mp he
  apply total_ok
  intro j hj
  apply scale_ok
  rw [←e]
  exact ok y hy j (by have := List.mem_range.mp hj; omega)

theorem subset_piece {n w A : ℕ} {S R : Rows} {P : Shelf} {T : Moments} {p : Pattern}
    (ok : ∀ z ∈ S, ∀ j ≤ n, Valid (2^w) n (fun i => T z.1 i j) (P z.1 j))
    (hp : p.length = 4) (sub : includes S R = true) (eg : Pool.grouped (expand R) = R)
    (hs : fits n w (quick A R P) = true) (c h : ℕ) (hc : c+h ≤ n) :
    Adaptive.piece (Adaptive.full n) p c (Adaptive.message (expand R) A T) h =
    run n w (rank w p) (fun b => weights A R b P) c h := by
  rw [show quick A R P = _ from funext (quick_eq A R P)] at hs
  exact (run_eq hp (fun i j _ => rank_eq w p i j) (subset_ok ok sub eg) hs c h hc).symm

theorem page_ok {n w : ℕ} {S : Rows} {P : Shelf} (e : verify n w S P = true) :
    ∀ z ∈ S, ∀ j ≤ n, Valid (2^w) n (fun i => trim n z.1 i j) (P z.1 j) := by
  intro z hz j hj
  have eq := List.all_eq_true.mp (List.all_eq_true.mp e z hz) j (List.mem_range.mpr (by omega))
  rw [←of_decide_eq_true eq]
  exact source_ok _ _ _
#print axioms subset_piece
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
