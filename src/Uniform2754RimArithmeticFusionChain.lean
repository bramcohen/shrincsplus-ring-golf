import Uniform2754RimArithmeticEndIntervalBridge
import Uniform2754RimArithmeticFusionStage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
set_option maxHeartbeats 1500000
section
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
end

structure Chain (n w A : ℕ) (T : Moments) (need : Need) (R : Adaptive.Support) (x : Values) : Prop where
  safe : R.all (allowed n w A (shelf n w T)) = true
  result : ∀ c h, c+h ≤ n → need c h →
    (R.map (value n w A (shelf n w T) c h)).sum = x c h

variable {n w A : ℕ} {T : Moments} {need : Need} {R S : Adaptive.Support} {x y z : Values}

theorem Chain.join (a : Chain n w A T need R x) (b : Chain n w A T need S y)
    (sum : ∀ c h, c+h ≤ n → need c h → x c h + y c h = z c h) :
    Chain n w A T need (R ++ S) z := by
  constructor
  · simp only [List.all_append,a.safe,b.safe,Bool.and_self]
  · intro c h hc hn
    rw [List.map_append,List.sum_append,a.result c h hc hn,b.result c h hc hn,sum c h hc hn]

theorem Chain.finish {hs : List ℕ} {u : Cut} (a : Chain n w A T need R x)
    (e : Adaptive.Covers hs u R) : Table n w A T hs u need x := by
  refine ⟨[R],by simpa using e,?_,?_⟩
  · simpa using a.safe
  · intro c h hc hn
    refine ⟨fun _ => x c h,?_,by simp⟩
    simpa using a.result c h hc hn

private theorem total_congr {α : Type} {l : List α} {f g : α → Data}
    (eq : ∀ i ∈ l, f i = g i) : total l f = total l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change plus (f i) (total l f) = plus (g i) (total l g)
    rw [eq i List.mem_cons_self,ih (fun j hj => eq j (List.mem_cons_of_mem _ hj))]

theorem fits_of_pages {R S : Rows} {P : Shelf} {p : Pattern}
    (e : ∀ z ∈ S, ∀ j ≤ n, shelf n w T z.1 j = P z.1 j)
    (hp : p.length = 4) (sub : includes S R = true) (eg : Pool.grouped (expand R) = R)
    (hs : fits n w (quick A R P) = true) :
    allowed n w A (shelf n w T) (p,expand R) = true := by
  simp only [allowed,hp,beq_self_eq_true,columns,eg]
  apply List.all_eq_true.mpr
  intro b hb
  have eq : quick A R (shelf n w T) b = quick A R P b := by
    rw [quick_eq,quick_eq,weights,weights]
    apply total_congr
    intro r hr
    obtain ⟨z,hz,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp sub r hr)
    apply total_congr
    intro j hj
    have h : z.1 = r.1 := beq_iff_eq.mp he
    rw [← h,e z hz j (by have := List.mem_range.mp hb; have := List.mem_range.mp hj; omega)]
  rw [eq]
  exact List.all_eq_true.mp hs b hb

theorem trim_shelf {S : Rows} {P : Shelf} (e : verify n w S P = true) :
    ∀ z ∈ S, ∀ j ≤ n, shelf n w (trim n) z.1 j = P z.1 j := by
  have t : Cap.project n (trim n) = trim n := by
    funext v i j
    by_cases h : i+j ≤ n <;> simp [Cap.project,trim,h]
  intro z hz j hj
  rw [shelf,t]
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp e z hz) j
    (List.mem_range.mpr (by omega)))
theorem pair_chain {F G S : Rows} {P : Shelf} {p q : Pattern}
    (e : ∀ z ∈ S, ∀ j ≤ n, shelf n w T z.1 j = P z.1 j)
    (hp : p.length = 4) (hq : q.length = 4)
    (a : includes S F = true) (b : includes S G = true)
    (u : Pool.grouped (expand F) = F) (v : Pool.grouped (expand G) = G)
    (f : fits n w (quick A F P) = true) (g : fits n w (quick A G P) = true)
    (check : ∀ c h, c+h ≤ n → need c h →
      run n w (rank w p) (fun j => weights A F j P) c h +
      run n w (rank w q) (fun j => weights A G j P) c h = x c h) :
    Chain n w A T need [(p,expand F),(q,expand G)] x := by
  have s := fits_of_pages e hp a u f
  have t := fits_of_pages e hq b v g
  have ok : ∀ z ∈ S, ∀ j ≤ n, Valid (2^w) n (fun i => Cap.project n T z.1 i j) (P z.1 j) := by
    intro z hz j hj
    rw [←e z hz j hj]
    exact shelf_ready n w T z.1 j hj
  constructor
  · simp only [List.all_cons,s,t,List.all_nil,Bool.and_self]
  intro c h hc hn
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [checked (shelf_ready n w T) s hc,checked (shelf_ready n w T) t hc]
  exact (congrArg₂ (· + ·) (subset_piece ok hp a u f c h hc)
    (subset_piece ok hq b v g c h hc)).trans (check c h hc hn)

#print axioms pair_chain
#print axioms Chain.finish
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
