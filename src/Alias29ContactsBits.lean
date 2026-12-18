import Alias29ContactsRates
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts
set_option maxHeartbeats 450000
set_option maxRecDepth 8000

abbrev Bits (n : ℕ) := Fin n → Bool

def encode : (n : ℕ) → Bits n → ℕ
  | 0,_ => 0
  | n+1,b => 2*encode n (fun i => b i.castSucc) + (b (Fin.last n)).toNat

theorem small (n : ℕ) (b : Bits n) : encode n b < 2^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have e := ih (fun i => b i.castSucc)
    rw [encode,pow_succ]
    cases b (Fin.last n) <;> simp <;> omega

theorem faithful (n : ℕ) : Function.Injective (encode n) := by
  induction n with
  | zero => intro f g _;exact Subsingleton.elim _ _
  | succ n ih =>
    intro f g h
    rw [encode,encode] at h
    have e : f (Fin.last n) = g (Fin.last n) ∧
        encode n (fun i => f i.castSucc) = encode n (fun i => g i.castSucc) := by
      cases u : f (Fin.last n) <;> cases v : g (Fin.last n) <;>
        simp [u,v] at h ⊢ <;> omega
    funext i
    refine Fin.lastCases e.1 (fun j => ?_) i
    exact congrFun (ih e.2) j

theorem bitCount (n : ℕ) : Fintype.card (Bits n) = 2^n := by simp [Bits]

def read (p : Path) (a n : ℕ) : Bits n := fun i => p.dir (a+i.val)

theorem position (p : Path) (a n : ℕ) :
    (p.site (a+n)).val = ((p.site a).val * 2^n + encode n (read p a n)) % 2049 := by
  induction n with
  | zero => simp [encode,Nat.mod_eq_of_lt (p.site a).isLt]
  | succ n ih =>
    rw [←Nat.add_assoc,p.follows,encode,pow_succ,←Nat.mul_assoc]
    have h : (fun i : Fin n => read p a (n+1) i.castSucc) = read p a n := rfl
    rw [h]
    unfold step
    simp only [ih]
    change (2*(((p.site a).val * 2^n + encode n (read p a n)) % 2049) +
      (p.dir (a+n)).toNat)%2049 = ((p.site a).val * 2^n * 2 +
      (2 * encode n (read p a n) + (p.dir (a+n)).toNat))%2049
    omega

def endpoint (x n : ℕ) (b : Bits n) := (x*2^n+encode n b)%2049
def fiber (x n r : ℕ) := univ.filter (fun b : Bits n => endpoint x n b = r)

theorem fiberCap (x n r : ℕ) : (fiber x n r).card ≤ ceiling (2^n) := by
  refine le_trans ?_ (bandMax (x*2^n) (2^n) r)
  refine card_le_card_of_injOn (fun b => x*2^n+encode n b) ?_ ?_
  · intro b m
    have h := (mem_filter.mp m).2
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (small n b) _⟩,h⟩
  · intro b _ c _ e;exact faithful n (Nat.add_left_cancel e)

def firstFiber (u n x r : ℕ) :=
  univ.filter (fun z : Fin u × Bits n => z.1.val ≠ x ∧ endpoint z.1.val n z.2 = r)

theorem flatten_lt {a b n : ℕ} (h : a < b) (w : Bits n) : a*2^n + encode n w < b*2^n := by
  have t := Nat.mul_le_mul_right (2^n) (show a+1 ≤ b by omega)
  rw [Nat.add_mul,one_mul] at t
  have := small n w
  omega

theorem firstCap {u n x r : ℕ} (hx : x < u) (hr : r < 2049) :
    (firstFiber u n x r).card ≤ ceiling (u*2^n) - 2^n/2049 := by
  refine le_trans ?_ (initialMax hx hr)
  refine card_le_card_of_injOn (fun z => z.1.val*2^n + encode n z.2) ?_ ?_
  · intro z m
    obtain ⟨a,b⟩ := (mem_filter.mp m).2
    have e := flatten_lt z.1.isLt z.2
    dsimp only
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,b⟩,?_⟩
    intro k
    have t := mem_Ico.mp (mem_filter.mp k).1
    rcases lt_or_gt_of_ne a with l|l
    · have := flatten_lt l z.2;omega
    · have v := Nat.mul_le_mul_right (2^n) (show x+1 ≤ z.1.val by omega)
      rw [Nat.add_mul,one_mul] at v;omega
  · intro y _ z _ e
    dsimp only at e
    rcases lt_trichotomy y.1.val z.1.val with l|l|l
    · have := flatten_lt l y.2;omega
    · refine Prod.ext (Fin.ext l) (faithful _ ?_)
      rw [l] at e
      exact Nat.add_left_cancel e
    · have := flatten_lt l z.2;omega

#print axioms firstCap
#print axioms position
end Short2755.Primary.RootGame.Alias29.Reentry
