import ByOwner
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Measure Finset RootBudget RootPrice
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
abbrev L (r : Fin 15) := Fin (2 ^ roundL r)
abbrev W (r : Fin 15) := Fin (roundN r)
abbrev Front := Fin 64 × ((r : Fin 14) → L r.castSucc) × ((r : Fin 14) → W r.castSucc)
abbrev Guard := L (Fin.last 14) × W (Fin.last 14)
def attach (f : Front) (g : Guard) : Choice :=
  ⟨f.1,Fin.snoc (α := L) f.2.1 g.1,Fin.snoc (α := W) f.2.2 g.2⟩
def cut : Choice ≃ Front × Guard where
  toFun c := ((c.u,Fin.init c.lf,Fin.init c.wd), c.lf (Fin.last 14),c.wd (Fin.last 14))
  invFun p := attach p.1 p.2
  left_inv c := by simp only [attach, Fin.snoc_init_self]
  right_inv p := by simp only [attach, Fin.init_snoc,Fin.snoc_last]
def split (i : Fin 31) : Split i where
  B := Fin (load i) → Front
  A := Fin (load i) → Guard
  unpack := (Equiv.arrowCongr (Equiv.refl _) cut).trans
    (Equiv.arrowProdEquivProdArrow _ (fun _ => Front) (fun _ => Guard))

variable {f : Front} {g h : Guard} {U r : ℕ}
theorem early (U : ℕ) (hr : r < 14) : code U r < 14 := by
  match r with
  | 0 | 1 | 2 | 3 => simp [code] <;> split <;> decide
  | n+4 => exact hr

theorem lf (f : Front) (g h : Guard) (hr : r < 14) :
    (attach f g).leaf r = (attach f h).leaf r := by
  let j : Fin 14 := ⟨r,hr⟩
  simp only [Choice.leaf, dif_pos (show r < 15 by omega)]
  change ((attach f g).lf j.castSucc).val = ((attach f h).lf j.castSucc).val
  simp only [attach,Fin.snoc_castSucc]

theorem dg (f : Front) (g h : Guard) (hr : r < 14) (d : ℕ) :
    (attach f g).digit r d = (attach f h).digit r d := by
  let j : Fin 14 := ⟨r,hr⟩
  have e : (attach f g).wd j.castSucc = (attach f h).wd j.castSucc := by
    simp only [attach,Fin.snoc_castSucc]
  simp only [Choice.digit,Choice.digits,dif_pos (show r < 15 by omega)]
  rw [show (attach f g).wd ⟨r,by omega⟩ = (attach f h).wd ⟨r,by omega⟩ from e]

theorem trace (U : ℕ) (f : Front) (g h : Guard) (hr : r < 14) (o d : ℕ) :
    through U (attach f g) r o d = through U (attach f h) r o d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [through,through,ih]; unfold Whole2049.bit; rw [lf f g h (early U hr)]
theorem ownerEq (U : ℕ) (f : Front) (g h : Guard) (hr : r ≤ 14) :
    ownerAt U (attach f g) r = ownerAt U (attach f h) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [ownerAt,ownerAt,ih (by omega),trace U f g h (by omega)]
theorem loc (U : ℕ) (f : Front) (g h : Guard) {d : ℕ} (hr : r < 14 ∨ r = 14 ∧ d = 0) :
    pos U (attach f g) r d = pos U (attach f h) r d := by
  unfold pos
  rw [ownerEq U f g h (by omega)]
  rcases hr with hr|⟨_,rfl⟩
  · exact trace U f g h hr _ _
  · rfl

variable {q : ℕ} (b : Fin q → Front) (a c : Fin q → Guard)
def history (b : Fin q → Front) (a : Fin q → Guard) := Set.range (fun n => attach (b n) (a n))
theorem send (U : ℕ) (hr : r < 14) (d x j : ℕ) :
    sent U (history b a) r d x j → sent U (history b c) r d x j := by
  rintro ⟨_,⟨n,rfl⟩,e,v⟩
  refine ⟨_,⟨n,rfl⟩,?_,?_⟩
  · unfold RootPrice.sib Whole2049.bit at *
    rw [loc U (b n) (c n) (a n) (.inl hr),lf (b n) (c n) (a n) (early U hr)]
    exact e
  · rw [dg (b n) (c n) (a n) (early U hr)]
    exact v
theorem known (U : ℕ) {d x : ℕ} (hr : r < 14 ∨ r = 14 ∧ d = 0)
    (k : Known U (history b a) r d x) : Known U (history b c) r d x := by
  induction k with
  | seen v =>
    obtain ⟨_,⟨n,rfl⟩,e⟩ := v
    exact .seen ⟨_,⟨n,rfl⟩,(loc U (b n) (c n) (a n) hr).trans e⟩
  | lower lt _ ih => exact .lower lt (ih (by omega))
  | merge lt le _ ih =>
    exact .merge lt le fun l hl hn => ih l hl (fun t => hn (send b a c U lt _ _ _ t)) (.inl lt)

def home (i : Fin 31) (p : Front) : Fin 512 := lastOwner i (attach p (0,0))
theorem homeEq (i : Fin 31) (p : Front) (g : Guard) : home i p = lastOwner i (attach p g) := by
  unfold home lastOwner
  exact Fin.ext (congrArg (fun n : ℕ => n % 512) (ownerEq (16*2^layer i) p (0,0) g (r:=14) le_rfl))

variable (i : Fin 31) (v : Fin (load i) → Front) (x y : Fin (load i) → Guard)
theorem passesOf (j : Fin 512) (eq : ∀ n, home i (v n) = j → x n = y n)
    (t : Choice) (ht : lastOwner i t = j)
    (h : RootPrice.passes (16*2^layer i) (history v x) t) :
    RootPrice.passes (16*2^layer i) (history v y) t := by
  constructor
  · intro r hr d hd
    exact (h.1 r hr d hd).imp (send v x y _ hr _ _ _) (known v x y _ (.inl hr))
  · intro d hd
    obtain ⟨_,⟨n,rfl⟩,w,hh⟩ := h.2 d hd
    have e : home i (v n) = j := by
      rw [homeEq i _ (x n),← ht]
      unfold lastOwner
      exact Fin.ext (congrArg (fun n : ℕ => n % 512) w)
    refine ⟨_,⟨n,rfl⟩,?_⟩
    dsimp only
    rw [← eq n e]
    exact ⟨w,hh⟩
theorem localFunds (j : Fin 512) (eq : ∀ n, home i (v n) = j → x n = y n) :
    fundsAt (split i) v j x = fundsAt (split i) v j y := by
  classical
  unfold fundsAt group
  apply congrArg (umean Choice)
  funext t
  by_cases e : lastOwner i t = j
  · rw [if_pos e,if_pos e]
    unfold RootPrice.score
    have p := propext (Iff.intro (passesOf i v x y j eq t e)
      (passesOf i v y x j (fun n m => (eq n m).symm) t e))
    simp only [history] at p
    change (if RootPrice.passes (16*2^layer i) (Set.range fun n => attach (v n) (x n)) t then _ else _) =
      (if RootPrice.passes (16*2^layer i) (Set.range fun n => attach (v n) (y n)) t then _ else _)
    simp only [p]
  · rw [if_neg e,if_neg e]

variable {I A : Type}
def exchange (p : I → Prop) [DecidablePred p] (u : (I → A) × (I → A)) : (I → A) × (I → A) :=
  (fun i => if p i then u.2 i else u.1 i, fun i => if p i then u.1 i else u.2 i)
theorem twice (p : I → Prop) [DecidablePred p] :
    Function.Involutive (exchange (A:=A) p) := by
  intro u
  apply Prod.ext <;> funext n <;> by_cases hp : p n <;> simp [exchange,hp]
def swap (p : I → Prop) [DecidablePred p] : Equiv.Perm ((I → A) × (I → A)) :=
  ⟨exchange p, exchange p, twice p, twice p⟩
theorem product [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    (p : I → Prop) [DecidablePred p] (f g : (I → A) → ℚ)
    (hf : ∀ x y, (∀ n, ¬ p n → x n = y n) → f x = f y)
    (hg : ∀ x y, (∀ n, p n → x n = y n) → g x = g y) :
    umean (I → A) (fun a => f a * g a) = umean (I → A) f * umean (I → A) g := by
  let e := swap (A := A) p
  let F : (I → A) × (I → A) → ℚ := fun u => f u.1 * g u.1
  have r : umean _ F = umean _ (fun u => F (e u)) := by
    unfold umean
    rw [Equiv.sum_comp e F]
  have h : (fun u => F (e u)) = (fun u => f u.1 * g u.2) := by
    funext u
    exact congrArg₂ (· * ·) (hf (e u).1 u.1 (fun n hn => if_neg hn))
      (hg (e u).1 u.2 (fun n hn => if_pos hn))
  rw [h,umean_prod,umean_prod] at r
  simp only [F,umean_const] at r
  rw [r]
  unfold umean
  simp only [← mul_sum,← div_mul_eq_mul_div,← sum_mul,← sum_div]
  ring

theorem joint (b : (split i).B) (j k : Fin 512) (ne : j ≠ k) (f g : ℚ → ℚ) :
    umean (split i).A (fun a => f (fundsAt (split i) b j a) * g (fundsAt (split i) b k a)) =
    umean (split i).A (fun a => f (fundsAt (split i) b j a)) *
      umean (split i).A (fun a => g (fundsAt (split i) b k a)) := by
  let v : Fin (load i) → Front := b
  exact product (I := Fin (load i)) (A := Guard) (fun n => home i (v n) = k)
    (fun a => f (fundsAt (split i) b j a)) (fun a => g (fundsAt (split i) b k a))
    (fun x y h => congrArg f (localFunds i v x y j fun n e => h n (e ▸ ne)))
    (fun x y h => congrArg g (localFunds i v x y k h))

theorem ok : JointOK (split i) := fun b j k ne => (joint i b j k ne id id).le

theorem allRows (w : Row) :
    total w price ≤ ∑ i, Cells.weight w i * ceiling (split i) := cover w split ok
#print axioms joint
#print axioms allRows
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal
