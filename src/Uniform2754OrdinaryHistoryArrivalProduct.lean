import Alias29ContactsPairRoles
import Alias29ContactsPairDuty
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
section
section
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

variable {H X : Type} {s : Finset H} {k : ℕ} {p : X → Path} {u b : ℕ} {key : X → Fin u}
    {w : Path} {Z : H → Finset X} {M : H → ℚ} {g : H → Status}

def excess (s : Finset H) (k : ℕ) (f : H → ℚ) :=
  ∑ A ∈ s.powerset.filter (fun A => k ≤ A.card), ∏ j ∈ A, f j

theorem geometric {z : ℚ} (hz : 1 ≤ z) {f : H → ℚ} (nn : ∀ j,0 ≤ f j) :
    excess s k f ≤ (∏ j ∈ s,(1+z*f j))/z^k := by
  have pos : 0 < z := by linarith
  rw [le_div_iff₀ (by positivity),mul_comm, excess,mul_sum,prod_one_add]
  refine le_trans (b:=∑ A ∈ s.powerset.filter (fun A => k ≤ A.card),∏ j ∈ A,z*f j)
    (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
  · intro A hA
    rw [prod_mul_distrib,prod_const]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz (mem_filter.mp hA).2)
      (prod_nonneg fun j _ => nn j)
  intro A _ _
  exact prod_nonneg (fun j _ => mul_nonneg pos.le (nn j))

theorem menuPositive (g : Status) (u b : ℕ) (m : Run → Bool) :
    0 ≤ mass g u b m := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
  exact costPos ..

theorem excess28 {z : ℚ} (hz : 1 ≤ z) (hs : s.card ≤ 28) (hu : Width u)
    (old : ∀ j ∈ s,History p key w (Z j) b (M j) (g j)) (off : ∀ j ∈ s,(g j).live=false)
    (m : H → Run → Bool) :
    excess s k (fun j => mass (g j) u b (m j)) ≤ (1+z/32)^28/z^k := by
  have pos : 0 < z := by linarith
  apply (geometric hz (fun j => menuPositive (g j) u b (m j))).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans (b:=∏ _j ∈ s, (1+z/32)) (prod_le_prod ?_ ?_)
  · rw [prod_const]
    exact pow_le_pow_right₀ (by linarith) hs
  · intro j _
    have := menuPositive (g j) u b (m j)
    positivity
  intro j hj
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (massSmall hu (old j hj) (off j hj) (m j)) pos.le).trans (by ring_nf;exact le_rfl))

theorem sixteen (hs : s.card ≤ 28) (hu : Width u)
    (old : ∀ j ∈ s,History p key w (Z j) b (M j) (g j)) (off : ∀ j ∈ s,(g j).live=false)
    (m : H → Run → Bool) :
    excess s 16 (fun j => mass (g j) u b (m j)) ≤ 2 / (10:ℚ)^16 :=
  (excess28 (k:=16) (z:=43) (by norm_num) hs hu old off m).trans (by norm_num)

theorem twentyFour (hs : s.card ≤ 28) (hu : Width u)
    (old : ∀ j ∈ s,History p key w (Z j) b (M j) (g j)) (off : ∀ j ∈ s,(g j).live=false)
    (m : H → Run → Bool) :
    excess s 24 (fun j => mass (g j) u b (m j)) ≤ 8 / (10:ℚ)^32 :=
  (excess28 (k:=24) (z:=192) (by norm_num) hs hu old off m).trans (by norm_num)

#print axioms geometric
#print axioms excess28
#print axioms sixteen
#print axioms twentyFour
end

section
variable {X : Type} {p : X → Path} {u b : ℕ} {key : X → Fin u}
    {w : Path} {Z : Finset X} {M : ℚ} {g : Status} {z : ℚ}

def extra (l : Role) (g : Status) (r : Choice) :=
  l = none ∧ g.live=false ∧ r.shape≠.dark

def single (u b : ℕ) (z : ℚ) (l : Role) (g : Status) (r : Choice) :=
  cost g u b false r * (if extra l g r then z else 1)

def factor (u b : ℕ) (z : ℚ) (l : Role) (g : Status) (f : Fin 4 → Bool) :=
  ∑ i, single u b z l g ((offers g u b f l).get i)

theorem asList (l : Role) (f : Fin 4 → Bool) :
    factor u b z l g f = ((offers g u b f l).map (single u b z l g)).sum := by
  unfold factor
  rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  change ((List.finRange (offers g u b f l).length).map
      ((single u b z l g) ∘ (offers g u b f l).get)).sum = _
  rw [←List.map_map,List.map_get_finRange]

theorem sumMul (L : List ℚ) (z : ℚ) : L.sum*z = (L.map (·*z)).sum := by
  induction L <;> simp_all [add_mul]

theorem free (hu : Width u) (old : History p key w Z b M g) (hz : 0 ≤ z)
    (off : g.live=false) (f : Fin 4 → Bool) :
    factor u b z none g f ≤ 1+z/32 := by
  rw [asList,offers,menu,off,if_neg Bool.false_ne_true]
  let L := active (starts u b)
  have no : Run.dark ∉ L := (menuSlots ⟨starts u b,by unfold starts;split_ifs <;> omega⟩).2
  change (((Run.dark :: L).map Choice.plain).map (single u b z none g)).sum ≤ _
  rw [List.map_map,List.map_cons,List.sum_cons]
  have head : (single u b z none g ∘ Choice.plain) .dark = 1 := by
    simp [single,extra,cost,Choice.shape]
  rw [head]
  apply add_le_add le_rfl
  have e : (L.map (single u b z none g ∘ Choice.plain)).sum =
      mass g u b (fun _ => false) * z := by
    unfold mass
    rw [sumMul,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r hr
    have ne : r ≠ .dark := fun h => no (h ▸ hr)
    simp [single,extra,Choice.shape,off,ne]
  rw [e]
  exact (mul_le_mul_of_nonneg_right (massSmall hu old off _) hz).trans (le_of_eq (by ring))

theorem center (u b : ℕ) (z : ℚ) (f : Fin 4 → Bool) :
    factor u b z none .centered f = 1 := by
  rw [asList]
  have nz (n : ℕ) : Run.initial n ≠ .dark := by simp
  norm_num [nz,offers,menu,Status.live,rootRuns,streaks,List.range_succ,single,extra,cost,
    Choice.shape,Status.rate,Run.atom,Run.streak,prepaid,Choice.radius,Run.wide]

def reserveCopies (r : Choice) := (r.shape.atom 1).copies * prepaid r.radius false

theorem reserveList : ∀ i : Fin 4, ∀ o d : Bool,
    ((Choice.reserved i.val o d).map reserveCopies).sum ≤ 128 ∧
    ∀ r ∈ Choice.reserved i.val o d,r.shape ≠ .dark := by decide +kernel

theorem reserveAux (hu : Width u) (old : History p key w Z b M g) (off : g.live=false)
    (l : Fin 4 × Bool) (L : List Choice) (nz : ∀ r ∈ L,r.shape ≠ .dark) :
    (L.map (single u b z (some l) g)).sum ≤ (8:ℚ)/4096/16 * (L.map reserveCopies).sum := by
  induction L with
  | nil => simp
  | cons r t ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
    apply add_le_add _ (ih fun x h => nz x (List.mem_cons_of_mem _ h))
    rw [single,cost,if_neg (nz r (by simp)),reserveCopies,Nat.cast_mul,
      if_neg (show ¬extra (some l) g r by simp [extra]),mul_one]
    apply le_trans (b:=(8:ℚ)/4096 * (r.shape.atom 1).copies /16 * prepaid r.radius false)
    · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (slotSmall hu old off _) (by positivity)) (by norm_num))
        (by positivity)
    exact le_of_eq (by ring)

theorem reserved (hu : Width u) (old : History p key w Z b M g)
    (l : Fin 4 × Bool) (f : Fin 4 → Bool) :
    factor u b z (some l) g f ≤ 1/64 := by
  obtain ⟨i,o⟩ := l
  rw [asList,offers]
  split
  · norm_num
  rename_i h
  have off : g.live=false := Bool.eq_false_iff.mpr (not_or.mp h).1
  obtain ⟨a,b⟩ := reserveList i o (f i)
  apply (reserveAux hu old off _ _ b).trans
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) (by norm_num))
  norm_num

#print axioms free
#print axioms center
#print axioms reserved
end

variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {u b : ℕ} {key : X → Fin u}
    {w : Path} {Z : H → Finset X} {M : H → ℚ} {g : H → Status} {z : ℚ} {m : Mask}

omit [DecidableEq H] in
theorem roleNumber (a : Labeling m H) :
    (univ.filter fun j => role a j ≠ none).card = m.card*2 := by
  have eq : (univ.filter fun j => role a j ≠ none) = univ.map a := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_map]
    rw [role]
    split <;> simp_all only [ne_eq,reduceCtorEq,not_false_eq_true,not_true_eq_false]
  rw [eq,card_map,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]

def count (g : H → Status) (r : H → Choice) :=
  (univ.filter fun j => (g j).live=false ∧ (r j).shape≠.dark).card

theorem countBound (a : Labeling m H) (r : H → Choice) :
    count g r ≤ (univ.filter fun j => extra (role a j) (g j) (r j)).card + m.card*2 := by
  rw [← roleNumber a]
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro j hj
  by_cases l : role a j = none
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,l,(mem_filter.mp hj).2⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,l⟩)

theorem markCost (g : Status) (u b : ℕ) (d : Bool) (r : Choice) :
    cost g u b d r ≤ cost g u b false r := by
  unfold cost
  split
  · exact le_rfl
  apply mul_le_mul_of_nonneg_left _ (by have := g.ratePos u b r.shape.first;positivity)
  have h := (allPaid r).1
  norm_cast
  cases d <;> rcases h with h|h|h <;> simp [prepaid,h]

theorem inflation (hz : 1 ≤ z) (a : Labeling m H) (r : H → Choice) (v : H → Bool)
    {k : ℕ} (h : k + m.card*2 ≤ count g r) :
    (∏ j,cost (g j) u b (v j) (r j)) * z^k ≤
      ∏ j,single u b z (role a j) (g j) (r j) := by
  unfold single
  rw [prod_mul_distrib,←prod_filter,prod_const]
  have hz' : 0 ≤ z := by linarith
  exact mul_le_mul (prod_le_prod (fun _ _ => costPos ..) (fun _ _ => markCost ..))
    (pow_le_pow_right₀ hz (by have := countBound (g:=g) a r;omega)) (by positivity)
    (prod_nonneg fun _ _ => costPos ..)

theorem factorPos (hz : 0 ≤ z) (g : Status) (f : Fin 4 → Bool) (l : Role) :
    0 ≤ factor u b z l g f := by
  apply sum_nonneg
  intro j _
  unfold single
  apply mul_nonneg (costPos ..)
  split <;> positivity

omit [DecidableEq H] in
theorem factorBound (hu : Width u) (old : ∀ j,History p key w (Z j) b (M j) (g j))
    (hz : 0 ≤ z) (a : Labeling m H) (f : Fin 4 → Bool) :
    (∏ j,factor u b z (role a j) (g j) f) ≤
      (1+z/32)^Fintype.card H * (1/64:ℚ)^(m.card*2) := by
  rw [←roleNumber a,←prod_const,prod_filter,←card_univ,←prod_const,←prod_mul_distrib]
  apply prod_le_prod (fun _ _ => factorPos hz ..)
  intro j _
  cases he : role a j with
  | none =>
    rw [if_neg (by simp),mul_one]
    cases h : (g j).live with
    | false => exact free hu (old j) hz h f
    | true =>
      have e : g j=.centered := by cases t : g j <;> simp [t,Status.live] at h ⊢
      rw [e,center]
      linarith
  | some l =>
    rw [if_pos (by simp)]
    exact (reserved hu (old j) l f).trans (by linarith)

#print axioms factorBound
#print axioms inflation
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
