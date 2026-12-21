import Uniform2754ChainRepairRoundCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded
open _root_.Alias29
noncomputable section

/-- Reduce the index before entering the continuation so the kernel can reuse identical calls. -/
def bindN (n : Nat) (f : Nat → Nat) := Nat.casesOn (motive := fun _ => Nat) (Nat.add n 1) 0 f

def addN (f : Nat → Nat) := Nat.rec (motive := fun _ => Nat) 0 (fun i v => Nat.add v (f i))

def topN (f : Nat → Nat) := Nat.rec (motive := fun _ => Nat) 0 (fun i v => cond (Nat.ble v (f i)) (f i) v)

def facN := Nat.rec (motive := fun _ => Nat) 1 (fun i v => Nat.mul (Nat.add i 1) v)

def ch (n j : Nat) := cond (Nat.ble j n) (Nat.div (facN n) (Nat.mul (facN j) (facN (Nat.sub n j)))) 0

def Banks.g (A : Banks) (i l r : Nat) :=
  Nat.mul U (addN (fun a => addN (fun b =>
    Nat.mul (Nat.mul (Nat.mul (ch i a) (ch l b)) (Banks.guardWord a b))
      (Nat.mul (A.ways r (Nat.sub l b)) (facN (Nat.sub l b)))) (min l (4-a)+1)) (min i 4+1))

def tn (X : Profile) (r i : Nat) := topN (X i r) 5

def upper (X : Profile) (r a : Nat) := topN (tn X r) (Nat.add a 1)

def en (X : Profile) (r k i m : Nat) :=
  topN (X i r) (if k=0 then Banks.cardinal m+1 else min 4 (Banks.cardinal m+1))

def Banks.light (A : Banks) (X : Profile) (D a k d r : Nat) :=
  let x := mode 8 6 a
  let W := A.stored x k d
  ceilQ (addN (fun i => addN (fun m =>
    Nat.mul (Nat.mod (Nat.shiftRight (W m) (Nat.mul 144 i)) (2^144))
      (if a<6 then bindN (Banks.cardinal m) (X i r) else en X r k i m)) 16) (Nat.add a 1)) (divisor x k d*D)

def Banks.go (A : Banks) (X : Profile) (D : Nat) (k h : Nat) :=
  addN (fun d => Nat.mul (ch h d) (bindN (Nat.add k d) fun a =>
    bindN (Nat.sub h d) fun r =>
      if a<18 then A.light X D a k d r else Nat.mul (6^d) (ceilQ (upper X r a) D))) (Nat.add h 1)

def Banks.fast (A : Banks) (m : Nat) :=
  A.go (fun i l r => bindN (Nat.add m r) (A.g i l)) Banks.meter
end

open Banks

theorem bindNEq (n : Nat) (f : Nat → Nat) : bindN n f = f n := by rfl

theorem addNEq (f : Nat → Nat) (n : Nat) : addN f n = FastRows.acc f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change addN f n + f n = _
    rw [ih, FastRows.acc]

theorem topNEq (f : Nat → Nat) (n : Nat) : topN f n = maxN f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cond (Nat.ble (topN f n) (f n)) (f n) (topN f n) = _
    rw [ih, maxN]
    cases h : Nat.ble (maxN f n) (f n) with
    | true => exact (Nat.max_eq_right (Nat.le_of_ble_eq_true h)).symm
    | false =>
      have : ¬ maxN f n ≤ f n := fun t => by rw [Nat.ble_eq_true_of_le t] at h; contradiction
      exact (Nat.max_eq_left (show f n ≤ maxN f n by omega)).symm

theorem facNEq (n : Nat) : facN n = FastEnd.fac n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (n+1)*facN n = _
    rw [ih, FastEnd.fac]

theorem chEq (i j : Nat) : ch i j = FastEnd.comb i j := by
  unfold ch FastEnd.comb
  simp only [facNEq]
  split
  · rename_i h
    rw [Nat.ble_eq_true_of_le h]
    rfl
  · rename_i h
    cases e : Nat.ble j i with
    | false => rfl
    | true => exact False.elim (h (Nat.le_of_ble_eq_true e))

theorem gEq (A : Banks) (i l r : Nat) : A.g i l r = A.guard i l r := by
  unfold g Banks.guard contribution
  simp only [addNEq, chEq, facNEq]
  rfl

theorem accLe {f g : Nat → Nat} (n : Nat) (h : ∀ i, i<n → f i ≤ g i) :
    FastRows.acc f n ≤ FastRows.acc g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [FastRows.acc, FastRows.acc]
    exact Nat.add_le_add (ih fun i e => h i (by omega)) (h n (by omega))

theorem maxLe {f : Nat → Nat} {x : Nat} (n : Nat) (h : ∀ i, i<n → f i ≤ x) :
    maxN f n ≤ x := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [maxN]
    exact Nat.max_le.mpr ⟨ih fun i e => h i (by omega), h n (by omega)⟩

theorem termLe {f : Nat → Nat} {i n : Nat} (h : i<n) : f i ≤ maxN f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [maxN]
    by_cases e : i=n
    · subst i; exact Nat.le_max_right _ _
    exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

theorem swept {p : Nat → Bool} {n : Nat} (h : sweep p n = true) :
    ∀ i, i<n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [sweep, Bool.and_eq_true] at h
    intro i hi
    by_cases e : i=n
    · subst i; exact h.2
    exact ih h.1 i (by omega)

private theorem cardTable :
    sweep (fun m => sweep (fun t => decide (subMask t m = true →
      cardinal t ≤ cardinal m ∧ (t ≠ 15 → cardinal t < 4))) 16) 16 = true := by
  decide +kernel

theorem enLe (X : Profile) (r k i m : Nat) (hm : m<16) :
    envelope k (fun j t => X j r (cardinal t)) i m ≤ en X r k i m := by
  rw [en, topNEq]
  apply maxLe
  intro t ht
  dsimp
  split
  · rename_i h
    rw [Bool.and_eq_true] at h
    have z := (of_decide_eq_true (swept (swept cardTable m hm) t ht)) h.1
    apply termLe
    split
    · exact Nat.lt_succ_of_le z.1
    · rename_i hk
      have hn : t ≠ 15 := by simpa [hk] using h.2
      have := z.2 hn
      omega
  · exact Nat.zero_le _

theorem cellEq (W : Nat → Nat) (i m : Nat) :
    Nat.mod (Nat.shiftRight (W m) (Nat.mul 144 i)) (2^144) = cell (2^144) W i m := by
  change (W m >>> (144*i)) % 2^144 = _
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  rfl

theorem ceilLe {a b : Nat} (d : Nat) (h : a≤b) : ceilQ a d ≤ ceilQ b d :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h d) 1)

theorem lightLe (A : Banks) (X : Profile) (D k d r : Nat) :
    A.exactEnd X D (k+d+r) k d ≤ A.light X D (k+d) k d r := by
  unfold exactEnd totalPrice Banks.take mulPage light
  dsimp only
  rw [Nat.add_sub_cancel_left, addNEq]
  apply ceilLe
  apply accLe
  intro i _
  rw [addNEq]
  apply accLe
  intro m hm
  rw [cellEq]
  apply Nat.mul_le_mul_left
  unfold mode
  split
  · rw [bindNEq]
    exact Nat.le_refl _
  · exact enLe X r k i m hm

theorem upperEq (X : Profile) (r a : Nat) : upper X r a = allTop X a r := by
  unfold upper allTop tn
  simp only [topNEq]

theorem goLe (A : Banks) (X : Profile) (D k h : Nat) :
    total (A.finish X D) k h ≤ A.go X D k h := by
  unfold total go
  rw [addNEq]
  apply accLe
  intro d hd
  rw [chEq, bindNEq, bindNEq]
  apply Nat.mul_le_mul_left
  change A.finish X D (k+h) k d ≤ if k+d<18 then A.light X D (k+d) k d (h-d)
    else 6^d * ceilQ (upper X (h-d) (k+d)) D
  rw [finish, upperEq]
  split
  · rw [show k+h=k+d+(h-d) by omega]
    exact lightLe _ _ _ _ _ _
  · rw [show k+h-(k+d)=h-d by omega]
    exact Nat.le_refl _

theorem fastLe (A : Banks) (m k h : Nat) : total (A.back m) k h ≤ A.fast m k h := by
  unfold fast back
  simp only [bindNEq, gEq]
  exact goLe _ _ _ _ _

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded
