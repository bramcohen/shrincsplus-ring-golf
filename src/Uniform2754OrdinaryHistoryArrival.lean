import Alias29ContactsPairRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {X : Type} {p : X → Path} {u b : ℕ} {key : X → Fin u}
    {w : Path} {Z : Finset X} {M : ℚ} {g : Status}

theorem startSmall (hu : Width u) (b : ℕ) :
    startRate u b ≤ (2:ℚ)/4096 := by
  rcases hu with rfl|rfl|rfl <;> unfold startRate num den <;> split_ifs <;> norm_num

theorem enterSmall (a i t : ℕ) (h : t ≤ 4) :
    enter a i t ≤ 8 := by
  unfold enter
  split_ifs <;> omega

theorem slotSmall (hu : Width u) (old : History p key w Z b M g) (off : g.live=false)
    (i : ℕ) : g.rate u b i ≤ (8:ℚ)/4096 := by
  cases g with
  | centered => contradiction
  | pending => exact (startSmall hu b).trans (by norm_num)
  | released a d r m =>
    have h := old.2.2.2.2.1.1
    have hr : premium r m ≤ 4 := by unfold premium;split <;> omega
    unfold Status.rate
    exact div_le_div_of_nonneg_right (by exact_mod_cast enterSmall (b-a) i _ hr) (by positivity)

def active (s : ℕ) := activeRuns s false ++ activeRuns s true

def copies (r : Run) : ℕ := (r.atom 1).copies * prepaid (Choice.plain r).radius false

theorem menuSlots : ∀ s : Fin 5,
    ((active s.val).map copies).sum ≤ 256 ∧ Run.dark ∉ active s.val := by decide +kernel

theorem rowSmall {a : ℚ} (h : ∀ i,g.rate u b i ≤ a)
    (r : Run) (m : Bool) (hz : r ≠ .dark) :
    cost g u b m (.plain r) ≤ a/16 * copies r := by
  have z := g.ratePos u b r.first
  have hm : prepaid (Choice.plain r).radius m ≤ prepaid (Choice.plain r).radius false := by
    cases m <;> cases h : r.wide <;> simp [prepaid,Choice.radius,h]
  rw [cost,Choice.shape,if_neg hz,copies,Nat.cast_mul]
  have ha := z.trans (h r.first)
  calc
    _ ≤ a * ((r.atom 1).copies:ℚ) / 16 * prepaid (Choice.plain r).radius false :=
      mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h r.first) (by positivity)) (by norm_num))
        (Nat.cast_le.mpr hm) (by positivity) (by positivity)
    _ = _ := by ring

theorem listSmall {a : ℚ} (h : ∀ i,g.rate u b i ≤ a) (m : Run → Bool)
    (L : List Run) (hz : Run.dark ∉ L) :
    (L.map fun r => cost g u b (m r) (.plain r)).sum ≤ a/16 * (L.map copies).sum := by
  induction L with
  | nil => simp
  | cons r t ih =>
    simp only [List.mem_cons,not_or] at hz
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
    exact add_le_add (rowSmall h r _ (Ne.symm hz.1)) (ih hz.2)

def mass (g : Status) (u b : ℕ) (m : Run → Bool) :=
  ((active (starts u b)).map fun r => cost g u b (m r) (.plain r)).sum

theorem massBound {a : ℚ} (h : ∀ i,g.rate u b i ≤ a) (m : Run → Bool) :
    mass g u b m ≤ a * 16 := by
  have lim : starts u b < 5 := by unfold starts;split_ifs <;> omega
  obtain ⟨l,r⟩ := menuSlots ⟨_,lim⟩
  have nn := (g.ratePos u b 0).trans (h 0)
  apply (listSmall h m _ r).trans
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr l) (by positivity)) ?_
  exact le_of_eq (by push_cast;ring)

theorem massSmall (hu : Width u) (old : History p key w Z b M g)
    (off : g.live=false) (m : Run → Bool) :
    mass g u b m ≤ 1/32 :=
  (massBound (slotSmall hu old off) m).trans (by norm_num)

theorem massPending (hu : Width u) (b : ℕ) (m : Run → Bool) :
    mass .pending u b m ≤ 1/128 :=
  (massBound (g:=.pending) (u:=u) (b:=b) (fun _ => startSmall hu b) m).trans (by norm_num)

#print axioms massSmall
#print axioms massPending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
