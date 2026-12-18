import Trim
namespace Short2755.Primary.Grid.Join.CoverageSplit.Rare
open ShrincsGolfCandidate.CodeW ShrincsGolfCandidate.CodeW.Mean Finset Measure Windows Credit Coverage Shared RootPrice
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000
variable {u : ℕ}
def top (u : ℕ) (c : Choice) := if u=16 then
    128*(c.u.val%16)+8*c.leaf 0 + c.leaf 2
  else 64*(c.u.val%32)+8*c.leaf 2 + c.leaf 3
theorem initial (hu : u=16 ∨ u=32) (c : Choice) : ownerAt u c 2 = top u c := by
  have a : c.leaf 0 < 16 := leaf_lt c 0
  have b : c.leaf 2 < 8 := leaf_lt c 2
  have d : c.leaf 3 < 8 := leaf_lt c 3
  have push (x y : ℕ) : (2*(x%2049)+y)%2049 = (2*x+y)%2049 := by
    have h : x % 2049 ≡ x [MOD 2049] := Nat.mod_mod _ _
    exact (h.mul_left 2).add_right y
  have h3 : ∀ z < 8, 2*(2*(z/4%2)+z/2%2)+z%2 = z := by decide
  have h4 : ∀ z < 16, 2*(2*(2*(z/8%2)+z/4%2)+z/2%2)+z%2 = z := by decide
  have p := h4 _ a
  have q := h3 _ b
  have l := h3 _ d
  rcases hu with rfl|rfl <;>
    norm_num [ownerAt,through,step,width,code,Whole2049.bit,roundL,top,push] <;> omega
theorem smallPos (hu : u=16 ∨ u=32) (c : Choice) (r d : ℕ) :
    pos u c r d < 2049 := by
  suffices ∀ x < 2049, ∀ n, through u c r x n < 2049 by
    unfold pos
    apply this
    cases r with
    | zero => rw [ownerAt]; rcases hu with rfl|rfl <;> omega
    | succ r =>
      rw [ownerAt]
      have hp : 0 < width u r := by unfold width roundL; split_ifs <;> omega
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      rw [hn,through]
      unfold step
      split <;> omega
  intro x hx n
  cases n with
  | zero => exact hx
  | succ n => rw [through]; unfold step; split <;> omega

theorem undo (hu : u=16 ∨ u=32) (c e : Choice) (r d : ℕ)
    (ok : r<13 ∨ r=13 ∧ d≤2)
    (bits : ∀ k<d, Whole2049.bit c (code u r) k = Whole2049.bit e (code u r) k)
    (h : pos u c r d = pos u e r d) : ownerAt u c r = ownerAt u e r := by
  induction d with
  | zero => exact h
  | succ d ih =>
    have m : ¬(r=13 ∧ d+1=width u r) := by
      rintro ⟨rfl,h⟩
      change d+1=3 at h
      omega
    apply ih (by omega) (fun k hk => bits k (by omega))
    change step u r d (pos u c r d) (Whole2049.bit c (code u r) d) =
      step u r d (pos u e r d) (Whole2049.bit e (code u r) d) at h
    simp only [step,if_neg m,bits d (Nat.lt_succ_self _)] at h
    have f : 2 * pos u c r d ≡ 2 * pos u e r d [MOD 2049] :=
      Nat.ModEq.add_right_cancel' (Whole2049.bit e (code u r) d) h
    have g := f.mul_left 1025
    rw [Nat.ModEq] at g
    have := smallPos hu c r d
    have := smallPos hu e r d
    omega
abbrev Label := Fin 9 × Fin 32 × Fin 16 × (Fin 9 → Fin 8) × Fin 4 × Fin 4 × (Fin 15 → Fin 255)
def remLeaf (u : ℕ) (c : Choice) :=
  if u = 16 then 8*(c.u.val/16)+c.leaf 3 else 16*(c.u.val/32)+c.leaf 0
def label (u : ℕ) (c : Choice) : Label :=
  (⟨pos u c 13 2 / 256,by
    have : pos u c 13 2 < 2049 := by
      change (2*pos u c 13 1 + Whole2049.bit c 13 1)%2049 < 2049
      omega
    omega⟩,
   ⟨remLeaf u c,by
     have a : c.leaf 0 < 16 := leaf_lt c 0
     have b : c.leaf 3 < 8 := leaf_lt c 3
     unfold remLeaf
     split <;> omega⟩,
   ⟨c.leaf 1,leaf_lt c 1⟩,
   fun j => ⟨c.leaf (j.val+4), by
     simpa [roundL,show ¬ j.val+4 < 2 by omega,show j.val+4 < 14 by omega] using leaf_lt c (j.val+4)⟩,
   ⟨c.leaf 13 / 2,by have h : c.leaf 13 < 8 := leaf_lt c 13; omega⟩,
   ⟨c.leaf 14,leaf_lt c 14⟩,c.wd)

theorem saved (hu : u=16 ∨ u=32) (c e : Choice)
    (he : ownerAt u c 14 = ownerAt u e 14) (hl : label u c = label u e) : c = e := by
  simp only [label,Prod.mk.injEq,Fin.mk.injEq] at hl
  obtain ⟨h9,hr,h1,hmid,half,rem⟩ := hl
  have h1 : c.leaf 1 = e.leaf 1 := congrArg Fin.val h1
  have h14 : c.leaf 14 = e.leaf 14 := congrArg Fin.val (Prod.mk.inj rem).1
  have hw := (Prod.mk.inj rem).2
  have h13c : c.leaf 13 < 8 := leaf_lt c 13
  have h13e : e.leaf 13 < 8 := leaf_lt e 13
  change (2*pos u c 13 2+Whole2049.bit c 13 2)%512 = (2*pos u e 13 2+Whole2049.bit e 13 2)%512 at he
  norm_num [Whole2049.bit,roundL] at he
  have l13 : c.leaf 13 = e.leaf 13 := by omega
  have hpos : pos u c 13 2 = pos u e 13 2 := by omega
  have base := undo hu c e 13 2 (by omega) (by intro j _; simp [Whole2049.bit,code,l13]) hpos
  have mid (j : ℕ) (a : 4 ≤ j) (b : j ≤ 12) : c.leaf j = e.leaf j := by
    have v := congrArg Fin.val (congrFun hmid ⟨j-4,by omega⟩)
    simp only [Nat.sub_add_cancel a] at v
    exact v
  have h3 : c.leaf (code u 3) = e.leaf (code u 3) := by
    have a : c.leaf 0 < 16 := leaf_lt c 0
    have b : c.leaf 3 < 8 := leaf_lt c 3
    have a' : e.leaf 0 < 16 := leaf_lt e 0
    have b' : e.leaf 3 < 8 := leaf_lt e 3
    rcases hu with rfl|rfl <;> norm_num [code,remLeaf] at hr ⊢ <;> omega
  have slots (r : ℕ) (a : 2 ≤ r) (b : r ≤ 12) : c.leaf (code u r) = e.leaf (code u r) := by
    by_cases g : r = 2
    · subst r; exact h1
    by_cases k : r = 3
    · subst r; exact h3
    rw [show code u r = r by unfold code; split <;> omega]
    exact mid r (by omega) b
  have rewind (r : ℕ) (a : 2 ≤ r) (b : r ≤ 13)
      (hc : ownerAt u c r = ownerAt u e r) : ownerAt u c 2 = ownerAt u e 2 := by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases g : r+1=2
      · rwa [g] at hc
      apply ih (by omega) (by omega)
      apply undo hu c e r (width u r) (by omega) _ hc
      intro j _
      unfold Whole2049.bit
      rw [slots r (by omega) (by omega)]
  have start := rewind 13 (by decide) (by decide) base
  rw [initial hu c, initial hu e] at start
  have ini : c.u.val = e.u.val ∧ c.leaf 0 = e.leaf 0 ∧ c.leaf 2 = e.leaf 2 ∧ c.leaf 3 = e.leaf 3 := by
    have a : c.leaf 0 < 16 := leaf_lt c 0
    have b : c.leaf 3 < 8 := leaf_lt c 3
    have a' : e.leaf 0 < 16 := leaf_lt e 0
    have b' : e.leaf 3 < 8 := leaf_lt e 3
    have z : c.leaf 2 < 8 := leaf_lt c 2
    have z' : e.leaf 2 < 8 := leaf_lt e 2
    rcases hu with rfl|rfl <;> norm_num [top,remLeaf] at hr start <;> omega
  apply choiceEquiv.injective
  refine Prod.ext (Fin.ext ini.1) (Prod.ext ?_ hw)
  change c.lf = e.lf
  funext i
  apply Fin.ext
  rw [←leaf_eq,←leaf_eq]
  by_cases mm : 4 ≤ i.val ∧ i.val ≤ 12
  · exact mid _ mm.1 mm.2
  have ii : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 13 ∨ i.val = 14 := by omega
  rcases ii with x|x|x|x|x|x <;> rw [x] <;> omega

theorem smallFiber {A B : Type} [Fintype A] [Fintype B]
    (f : A → ℕ) (g : A → B) (j : ℕ)
    (inj : ∀ x y, f x = f y → g x = g y → x=y) :
    (univ.filter (fun x => f x = j)).card ≤ Fintype.card B := by
  rw [←card_univ]
  exact card_le_card_of_injOn g (fun _ _ => mem_univ _)
    (fun c hc e he => inj c e ((mem_filter.mp hc).2.trans (mem_filter.mp he).2.symm))

theorem allCaps (i : Fin 31) : CapAt i := by
  let u := 16*2^layer i
  have hu : u=16 ∨ u=32 := by unfold u layer; split <;> norm_num
  intro j
  let s := univ.filter fun c : Choice => endAt i c = j
  have h : s.card ≤ Fintype.card Label := smallFiber (endAt i) (label u) j (saved hu)
  have h' : s.card * 4096 ≤ 9 * Fintype.card Choice := by
    apply (Nat.mul_le_mul_right 4096 h).trans
    rw [card_choice]
    norm_num [Label,Fintype.card_fun]
  unfold umean
  rw [sum_boole,div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast h'

theorem truncate16 (w : Row) (hw : w ∈ tightTable) :
    Ledger.total w id ≤ partialBill w id 16 + (1/20000) * (part true w).m ∧
    Ledger.total w price ≤ partialBill w price 16 + (1/20000) * (part true w).m :=
  paired w hw allCaps
theorem truncate17 (w : Row) (hw : w ∈ tightTable) :
    Ledger.total w id ≤ partialBill w id 17 + (1/10000000) * (part true w).m ∧
    Ledger.total w price ≤ partialBill w price 17 + (1/10000000) * (part true w).m :=
  ⟨payCut w hw allCaps id (fun _ _ _ => le_rfl) (by norm_num) seventeen,
   payCut w hw allCaps price (fun _ _ hy => Flex.fullIncrement hy) (by norm_num) seventeen⟩
#print axioms truncate17
#print axioms allCaps
#print axioms truncate16
end Short2755.Primary.Grid.Join.CoverageSplit.Rare
