import Uniform2754RimArithmeticFusionCompact
import Uniform2754RimArithmeticFusionRun
import Uniform2754RimArithmeticEndReducedGuard
import Uniform2754RimArithmeticScaleAdaptivePlain
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
section
def trim (n : ℕ) : Moments := fun v i j =>
  if i+j ≤ n then reducedGuard v i j / 1020^(78-n) else 0

theorem trim_eq {n i j : ℕ} (v : Cut) (hn : n ≤ 78) (hij : i+j ≤ n) :
    trim n v i j = Cap.guards n v i j := by
  rw [trim,if_pos hij,reducedGuard_eq,Cap.guards_eq n v i j hij hn,
    Int.mul_ediv_cancel_left _ (by positivity)]

def verify (n w : ℕ) (R : Rows) (P : Shelf) :=
  R.all fun z => (List.range (n+1)).all fun j =>
    decide (source (2^w) n (fun i => trim n z.1 i j) = P z.1 j)

theorem verify_ok {n w b : ℕ} {L : Pool.Hist (Cut × ℕ)} {P : Shelf}
    (A : ℕ) (e : verify n w (Pool.grouped L) P = true) (hb : b ≤ n) :
    Valid (2^w) n (fun i => Adaptive.message L A (trim n) i b)
       (weights A (Pool.grouped L) b P) := by
  simp only [← message_eq, weights,Pool.merge]
  apply total_ok
  intro z hz
  apply total_ok
  intro j hj
  apply scale_ok
  have hj' := List.mem_range.mp hj
  have h := List.all_eq_true.mp (List.all_eq_true.mp e z hz) j (List.mem_range.mpr (by omega))
  rw [←of_decide_eq_true h]
  exact source_ok _ _ _

theorem piece_guard {n c h : ℕ} (L : Pool.Hist (Cut × ℕ)) (A : ℕ) (p : Pattern)
    (hn : n ≤ 78) (hh : c+h ≤ n) :
    Adaptive.piece (Adaptive.full n) p c (Adaptive.message L A (Cap.guards n)) h =
    Adaptive.piece (Adaptive.full n) p c (Adaptive.message L A (trim n)) h := by
  unfold Adaptive.piece
  apply congrArg List.sum
  apply List.map_congr_left
  intro f hf
  have := List.mem_range.mp hf
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  congr 1
  unfold Adaptive.message Pool.eval
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  congr 1
  unfold Adaptive.conv
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  rw [trim_eq _ hn (by omega)]
#print axioms piece_guard
end

abbrev Job := Pattern × Pool.Hist (Cut × ℕ)

def columns (A : ℕ) (P : Shelf) (z : Job) := quick A (Pool.grouped z.2) P

def allowed (n w A : ℕ) (P : Shelf) (z : Job) :=
  (z.1.length == 4) && fits n w (columns A P z)

def value (n w A : ℕ) (P : Shelf) (c h : ℕ) (z : Job) :=
  split n w (rank w z.1) (columns A P z) c h

def Ready (n w : ℕ) (P : Shelf) (T : Moments) :=
  ∀ v j, j ≤ n → Valid (2^w) n (fun i => T v i j) (P v j)

theorem checked {n w A c h : ℕ} {P : Shelf} {z : Job} {T : Moments}
    (ok : Ready n w P T) (hz : allowed n w A P z = true) (hc : c+h ≤ n) :
    value n w A P c h z =
    Adaptive.piece (Adaptive.full n) z.1 c (Adaptive.message z.2 A T) h := by
  obtain ⟨hp,hs⟩ := Bool.and_eq_true_iff.mp hz
  rw [value,split_eq]
  have eq : calculate n w (rank w z.1) (columns A P z) c h =
      run n w (rank w z.1) (columns A P z) c h := by
    unfold columns
    rw [calculate_eq,show quick A (Pool.grouped z.2) P = _ from funext (quick_eq A (Pool.grouped z.2) P)]
  rw [eq]
  refine run_eq (beq_iff_eq.mp hp) (fun i j _ => rank_eq w z.1 i j) ?_ hs c h hc
  intro b hb
  rw [columns,quick_eq]
  simp only [←message_eq]
  exact weights_ok A z.2 b P T (fun v j hj => ok v j (hj.trans hb))

theorem stage {n w A c h : ℕ} {P : Shelf} {T : Moments}
    {hs : List ℕ} {u : Cut} (chunks : List Adaptive.Support)
    (cover : Adaptive.Covers hs u chunks.flatten)
    (ok : Ready n w P T)
    (sym : ∀ v i j, i+j ≤ n → T v.swap i j = T v i j)
    (good : ∀ L ∈ chunks, L.all (allowed n w A P) = true)
    (hc : c+h ≤ n) (answers : Adaptive.Support → ℤ)
    (ha : ∀ L ∈ chunks, (L.map (value n w A P c h)).sum = answers L) :
    Cap.block n hs A T u c h = (chunks.map answers).sum := by
  rw [← Adaptive.plain_certificate n hs A T u _ cover sym c h hc (value n w A P c h)
    (fun z hz => by
      obtain ⟨L,hL,hz⟩ := List.mem_flatten.mp hz
      exact checked ok (List.all_eq_true.mp (good L hL) z hz) hc)]
  rw [List.map_flatten,List.sum_flatten,List.map_map]
  exact congrArg List.sum (List.map_congr_left ha)

#print axioms stage
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
