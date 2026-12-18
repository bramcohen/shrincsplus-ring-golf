import Uniform2754HighSourceOrbitRebate
import Alias29WaveStats
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
def fees (M : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => M (i+1)*2^h + fees M (i+1) h

variable {H : Type} [Fintype H] (p : Tapes H)
theorem chain (t : ℕ) (A E : Finset Site) (i h m : ℕ) (M : ℕ → ℕ)
    (u : t+(i+h) ≤ 46) (fin : E = known p (t+(i+h)))
    (cheap : ∀ j, m ≤ M (j+1))
    (cap : ∀ j, j ≤ i+h → ∀ z,(hits A j z).card ≤ M j) :
    unpaid p t A E i h + rebate p E (t+i) h m ≤ Fintype.card H*m + Fintype.card H * fees M i h := by
  induction h generalizing i with
  | zero =>
    have no : unpaid p t A E i 0 = 0 := by
      apply sum_eq_zero
      intro d hd
      have k : seek i d ∈ E := fin.symm ▸ (mem_filter.mp hd).2
      simp [counts,mark,k]
    rw [no,zero_add,fees,mul_zero,add_zero]
    refine le_trans (b:=∑ _ : H, m) (sum_le_sum ?_) (by simp)
    intro a _
    simp only [counts,mark]
    split <;> simp
  | succ h ih =>
    have eq : i + 1 + h = i + h.succ := by omega
    have k := ih (i+1) (by omega) (by rw [eq];exact fin) (by rw [eq];exact cap)
    have sc := transfer p t A E i h m (M (i+1)) (by omega) (cheap i) (cap _ (by omega))
    rw [fees,Nat.mul_add]
    omega

theorem start (t : ℕ) (E : Finset Site) (h : ℕ) :
    unpaid p t (known p t) E 0 h = fuel E (known p t) h := by
  have e (x : Site) : seek 0 (x,0)=x := by apply Fin.ext; simp [seek,Nat.mod_eq_of_lt x.isLt]
  unfold unpaid demand deck fuel
  rw [sum_filter,sum_product]
  simp [e]

theorem discounted (t h m : ℕ) (M : ℕ → ℕ)
    (u : t+h ≤ 46) (cheap : ∀ j, m ≤ M (j+1))
    (cap : ∀ j, j ≤ h → ∀ z,(hits (known p t) j z).card ≤ M j) :
    (known p t).card*2^h + rebate p (known p (t+h)) t h m ≤
    Fintype.card H*m + Fintype.card H * fees M 0 h + (known p (t+h)).card*M h := by
  have c := chain p t (known p t) (known p (t+h)) 0 h m M (by omega) (by simp) cheap
    (by simpa using cap)
  rw [start,Nat.add_zero] at c
  have g := fuelBound (known p t) (known p (t+h)) h (M h) (cap _ le_rfl)
  omega
#print axioms discounted
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
def terminal (q m e w : ℕ) := min 2 e * w + (e-2)*(w-q*m)
theorem credit (x b r d l e w : ℕ)
    (base : x ≤ b+l*w) (disc : x+r ≤ d+b+l*w)
    (earn : l*d ≤ r+d) (hl : l ≤ e) :
    x ≤ b + min 2 e * w + (e-2)*(w-d) := by
  by_cases h : l ≤ 2
  · have a := Nat.mul_le_mul_right w (le_min h hl)
    omega
  have he : 2 ≤ e := by omega
  rw [min_eq_left he]
  have rest := Nat.mul_le_mul_right (w-d) (show l-2 ≤ e-2 by omega)
  have pr : l*w ≤ 2*w + (l-2)*(w-d) + (l-2)*d := by
    rw [add_assoc,←Nat.mul_add]
    have j := Nat.mul_le_mul_left (l-2) (show w ≤ w-d+d by omega)
    have u : 2*w+(l-2)*w=l*w := by rw [←add_mul,show 2+(l-2)=l by omega]
    omega
  have dl : 2*d+(l-2)*d=l*d := by rw [←add_mul,show 2+(l-2)=l by omega]
  omega

variable {H : Type} [Fintype H] (p : Tapes H)
theorem earns (E : Finset Site) (t h m : ℕ) (compat : m=0 ∨ h=11) :
    E.card*(Fintype.card H*m) ≤ rebate p E t h m + Fintype.card H*m := by
  rcases compat with hm|he
  · simp [hm,rebate]
  have a (i : H) : m*E.card ≤ m*counts (mark E) h (p.pos i t)+m := by
    simpa only [Nat.mul_add,mul_one] using Nat.mul_le_mul_left m (firstLower h he E (p.pos i t))
  have b := sum_le_sum (s:=univ) fun i _ => a i
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_univ,←mul_assoc,mul_comm _ E.card] at b
  exact b

theorem pay (t h m e : ℕ) (M : ℕ → ℕ)
    (u : t+h ≤ 46) (cheap : ∀ j, m ≤ M (j+1)) (compat : m=0 ∨ h=11)
    (cap : ∀ j, j ≤ h → ∀ z,(hits (known p t) j z).card ≤ M j)
    (bound : (known p (t+h)).card ≤ e) :
    (known p t).card*2^h ≤ Fintype.card H * fees M 0 h + terminal (Fintype.card H) m e (M h) := by
  have b := discounted p t h 0 M u (fun _ => Nat.zero_le _) cap
  rw [mul_zero,zero_add] at b
  have d := discounted p t h m M u cheap cap
  unfold terminal
  rw [←add_assoc]
  exact credit _ _ _ _ _ _ _ ((Nat.le_add_right _ _).trans b) d (earns p _ _ _ _ compat) bound
#print axioms pay
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
def quote (q n r h e : ℕ) :=
  let M := width n q r
  let m := if h=11 then M 1 else 0
  q * fees M 0 h + terminal q m e (M h)

theorem widthLarge {k n q a r : ℕ} (s : k ≤ n) (t : a ≤ r) (j : ℕ) :
    width k q a j ≤ width n q r j := by
  unfold width
  exact min_le_min (min_le_min s le_rfl)
    (Nat.div_le_div_right (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right s _))
      (Nat.mul_le_mul_left _ t)))

variable {q t : ℕ} (p : Tapes (Fin q))

theorem stepQuote (t n r h e : ℕ) (t0 : 1 ≤ t) (u : t+h ≤ 45) (s : h ≤ 11)
    (bound : (known p (t+h)).card ≤ e) (cur : (known p t).card ≤ n)
    (run : (exits (available p (t-1))).card ≤ r) :
    (known p t).card*2^h ≤ quote q n r h e := by
  have sub := ordinary p (t-1)
  have card := cardinal p (Fintype.card_fin q).le (t-1)
  rw [Nat.sub_add_cancel t0] at sub card
  let M := width n q r
  let m := if h=11 then M 1 else 0
  have cheap (j : ℕ) : m ≤ M (j+1) := by
    unfold m
    split
    · exact widthMono n q r j
    exact Nat.zero_le _
  have compat : m=0 ∨ h=11 := by
    unfold m
    split
    · exact Or.inr (by assumption)
    · exact Or.inl rfl
  have cap (j : ℕ) (hj : j ≤ h) (z : Site) : (hits (known p t) j z).card ≤ M j :=
    (paid sub card j (hj.trans s) z).trans (widthLarge cur run j)
  have b := pay p t h m e M (by omega) cheap compat cap bound
  rw [Fintype.card_fin] at b
  exact b

theorem stepLimits (t : ℕ) (ht : 1 ≤ t) (hu : t ≤ 45) :
    let k := (known p t).card
    let a := (exits (available p (t-1))).card
    a ≤ k+q ∧ a+k ≤ 2049 ∧ (known p (t-1)).card+a ≤ k+q := by
  have b := boundaries (available p (t-1))
  have s := card_le_card (ordinary p (t-1))
  have c := cardinal p (Fintype.card_fin q).le (t-1)
  rw [Nat.sub_add_cancel ht] at s c
  have d := predecessor p (t-1) (by omega)
  exact ⟨b.1.trans c,(Nat.add_le_add_left s _).trans b.2,d.trans c⟩
#print axioms stepQuote
#print axioms stepLimits
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
def reach (z t : ℕ) := bound z (46-t)

def scan (q t z d stop : ℕ) : ℕ → List ℕ → Bool
  | n, [] => decide (n ≤ stop)
  | n, x::xs =>
    let h := x % 16
    let a := x / 16
    let r := min (2049-a) (n+q-d)
    decide (0 < h ∧ h ≤ 11 ∧ t+h ≤ 45 ∧ 1 ≤ a ∧
        quote q n r h (reach z (t+h)) < a*2^h) && scan q t z d stop (a-1) xs

variable {q : ℕ} (p : Tapes (Fin q))

theorem screened {t z d stop : ℕ} (t0 : 1 ≤ t)
    (old : ∀ j, t < j → j ≤ 45 → (known p j).card ≤ reach z j)
    (claim : d ≤ (known p (t-1)).card)
    (n : ℕ) (xs : List ℕ) (start : (known p t).card ≤ n)
    (check : scan q t z d stop n xs = true) :
    (known p t).card ≤ stop := by
  induction xs generalizing n with
  | nil =>
    rw [scan,decide_eq_true_eq] at check
    exact start.trans check
  | cons x xs ih =>
    rw [scan] at check
    simp only [Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨hp,hh,ht,ha,c⟩,rec⟩ := check
    apply ih _ _ rec
    by_contra! hi
    have base : x/16 ≤ (known p t).card := by omega
    obtain ⟨_,a,b⟩ := stepLimits p t t0 (by omega)
    have r : (exits (available p (t-1))).card ≤ min (2049-x/16) (n+q-d) := by
      apply le_min <;> omega
    have k := stepQuote p t n _ (x%16) _ t0 ht hh (old _ (by omega) ht) start r
    exact c.not_ge ((Nat.mul_le_mul_right _ base).trans k)
#print axioms screened
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
def checks (q z u d t : ℕ) (a b : List ℕ) : Bool :=
  let n := min (min 2049 (reach z t)) (reach d (t+1))
  scan q t u 0 (reach u t) n a &&
    decide (q ≤ reach d t) && scan q t u (reach d t + 1) (reach d t - q) (reach u t) b

def Book (q z u d : ℕ) : Prop :=
  q ≤ reach u 46 ∧ reach z 45 ≤ reach u 45 ∧ reach u 45 + q ≤ reach d 45 ∧
  ∀ t, 1 ≤ t → t < 45 → ∃ a b, checks q z u d t a b = true

variable {q : ℕ} (p : Tapes (Fin q))

theorem covered {u d z : ℕ} (v : valid q z) (book : Book q z u d) (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 45) :
    (known p (46-n)).card ≤ bound u n ∧ (known p (46-n-1)).card ≤ bound d n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let t := 46-n
    have t0 : 1 ≤ t := by unfold t;omega
    have t1 : t ≤ 45 := by unfold t;omega
    have zt : (known p t).card ≤ reach z t := by
      unfold reach t
      rw [show 46-(46-n)=n by omega]
      exact globalCap p (Fintype.card_fin q).le v n hi
    have limits := stepLimits p t t0 t1
    change (known p t).card ≤ bound u n ∧ (known p (t-1)).card ≤ bound d n
    have switchIndex (w : ℕ) : bound w n = reach w t := by
      unfold reach t
      rw [show 46-(46-n)=n by omega]
    rw [switchIndex u,switchIndex d]
    by_cases eq : t = 45
    · rw [eq] at zt limits ⊢
      have a := zt.trans book.2.1
      have b := book.2.2.1
      exact ⟨a,by dsimp only at limits; omega⟩
    obtain ⟨a,b,ch⟩ := book.2.2.2 t t0 (by omega)
    simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at ch
    have prev (s : ℕ) (l : t < s) (r : s ≤ 45) :
        (known p s).card ≤ reach u s ∧ (known p (s-1)).card ≤ reach d s := by
      have y := ih (46-s) (by unfold t at l;omega) (by omega) (by omega)
      rw [show 46-(46-s)=s by omega] at y
      exact y
    have c := (prev (t+1) (by omega) (by omega)).2
    rw [Nat.add_sub_cancel] at c
    have small : (known p t).card ≤ 2049 := (card_le_univ _).trans (Fintype.card_fin _).le
    have old := fun j l r => (prev j l r).1
    have cur := screened p t0 old (Nat.zero_le _) _ a (le_min (le_min small zt) c) ch.1.1
    refine ⟨cur,?_⟩
    by_contra! bad
    have extra := screened p t0 old (show reach d t + 1 ≤ _ from bad) _ b cur ch.2
    dsimp only at limits
    omega
#print axioms covered
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
def passed (q z u d : ℕ) : ℕ → List (List ℕ × List ℕ) → Bool
  | t, [] => decide (45 ≤ t)
  | t, (a,b)::xs => checks q z u d t a b && passed q z u d (t+1) xs

def good (q z u d : ℕ) (xs : List (List ℕ × List ℕ)) :=
  decide (q ≤ reach u 46 ∧ reach z 45 ≤ reach u 45 ∧ reach u 45 + q ≤ reach d 45) &&
    passed q z u d 1 xs

theorem witnessed {q z u d : ℕ} {xs : List (List ℕ × List ℕ)}
    (check : good q z u d xs = true) : Book q z u d := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨a,b,c⟩,k⟩ := check
  refine ⟨a,b,c,?_⟩
  generalize e : (1:ℕ) = s at k ⊢
  clear e
  induction xs generalizing s with
  | nil =>
    rw [passed,decide_eq_true_eq] at k
    intro t h g
    omega
  | cons x xs ih =>
    rcases x with ⟨x,y⟩
    rw [passed,Bool.and_eq_true] at k
    intro t h g
    by_cases eq : s=t
    · subst t;exact ⟨x,y,k.1⟩
    exact ih (s+1) k.2 t (by omega) g
#print axioms witnessed
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
