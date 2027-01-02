import Uniform2754HighSourceLast
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
section
section
variable (k : Fin 3) {n : ℕ} (H : Box n)

def terminalUnit : ℚ := 1/2048

theorem afterCut (free : ∀ a, Exposed k 34 (H a)) (a : Fin n) (s : Site) :
    probability (fun y => H a y ∧ (Event.path k y).site 45=s) ≤ probability (H a) * terminalUnit :=
  (pointAfter (free a) (by decide : 34≤45) (by decide) s).trans_eq (by norm_num [terminalUnit])

theorem endSites (free : ∀ a, Exposed k 34 (H a)) (T : Finset (Fin n)) (s : Fin n → Site) :
    probability (fun b => history H b ∧ ∀ a ∈ T, (Event.path k (b a)).site 45=s a) ≤
      probability (history H) * terminalUnit^T.card := by
  let P := fun a y => (Event.path k y).site 45=s a
  have q := historyHit T T (Subset.refl _) H P (fun _ => terminalUnit)
    (fun a _ => afterCut k H free a (s a))
  rw [prod_const] at q
  refine le_trans ?_ q
  apply probMono
  intro b e
  refine ⟨e.1,?_⟩
  intro a m
  have add (Q : Fin n → Ticket → Prop) (q : Q a (b a)) : a ∈ liveSet T Q b :=
    mem_filter.mpr ⟨m,q⟩
  exact add P (e.2 a m)

def lastFactor (n : ℕ) := n * terminalUnit + n*n*terminalUnit^2

theorem lastCost (free : ∀ a, Exposed k 34 (H a)) (x : Ticket) (i : ℕ) :
    tailCost (suffix k n x i) H ≤ probability (history H) * lastFactor n := by
  let d := (Event.terminal k x).mid
  let T : Fin n ⊕ (Fin n × Fin n) → Finset (Fin n) :=
    Sum.elim (fun a => {a}) (fun p => {p.1,p.2})
  let s : Fin n ⊕ (Fin n × Fin n) → Fin n → Site :=
    Sum.elim (fun _ _ => d) (fun p a => alternate d (decide (a≠p.1)))
  let B := fun j (b : Bucket n) => history H b ∧
    ∀ a ∈ T j, (Event.path k (b a)).site 45=s j a
  let A : Finset (Fin n ⊕ (Fin n × Fin n)) :=
    univ.filter (Sum.elim (fun _ => True) (fun p => p.1≠p.2))
  let C := fun j => probability (history H) * terminalUnit^(T j).card
  unfold tailCost
  refine le_trans (bucketUnion _ A B C ?_ (fun j _ => endSites k H free (T j) (s j))) ?_
  · rintro b ⟨v,u⟩
    have p := lastPairOfGuard k x b u.2
    obtain ⟨a,l⟩ := p false
    obtain ⟨c,r⟩ := p true
    rcases eitherParent l with m|m
    · exact ⟨.inl a,by simp [A],v,by simpa [T,s,d]⟩
    rcases eitherParent r with w|w
    · exact ⟨.inl c,by simp [A],v,by simpa [T,s,d]⟩
    have ne : a≠c := by
      rintro rfl
      have t := congrArg Fin.val (m.symm.trans w)
      simp [alternate] at t
      omega
    refine ⟨.inr (a,c),by simp [A,ne],v,?_⟩
    intro j hj
    simp only [T,Sum.elim_inr,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · simpa [s,d] using m
    simpa [s,d,Ne.symm ne] using w
  let D : Fin n ⊕ (Fin n × Fin n) → ℚ :=
    Sum.elim (fun _ => probability (history H) * terminalUnit)
      (fun _ => probability (history H) * terminalUnit^2)
  have eq (j) (m : j∈A) : C j = D j := by
    rcases j with a|⟨a,b⟩
    · simp [C,D,T]
    have ne : a≠b := (mem_filter.mp m).2
    simp [C,D,T,ne]
  rw [sum_congr rfl eq]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ A) ?_) ?_
  · intro j _ _
    have g := probNN (history H)
    rcases j with a|p <;> simp [terminalUnit] <;> positivity
  rw [Fintype.sum_sum_type]
  simp [lastFactor]
  linarith
#print axioms lastCost
end

section
variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ) (hi : i<44)

theorem frontCap (g : List Cover.Tile) (f : Fin g.length ↪ Fin n)
    (lo : i+1≤34) (last : ∀ j, i+1+(g.get j).1 ≤ 34) :
    priceBoxes (roleRule k x i g hi f).yes ≤
      priceBoxes (frontRule k x i g hi f).yes * lastFactor n := by
  rw [splitRoles,priceBoxes,sum_mul]
  apply sum_le_sum
  intro H e
  have free := frontFree k x (fun _ => 34) i hi g f (fun _ => lo) last
    (fun j => (last j).trans (by decide)) H e
  have u := lastCost k H free x i
  rw [historyProb] at u
  exact u

def threeFront (n : ℕ) (g : List Cover.Tile) :=
  if h : g.length≤n then
    (n.descFactorial g.length:ℚ) *
      priceBoxes (frontRule k x i g hi (Fin.castLEEmb h)).yes
  else 0

theorem earlyThree (early : i<26) {h : ℕ} (hh : h≤11) (lo : 2≤h) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => ∑ g ∈ Cover.triples.toFinset, threeFront k y i hi n g * lastFactor n) := by
  refine le_trans (canonicalThree k i hi hh lo) ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro y
  apply sum_le_sum
  intro g m
  have last (j : Fin g.length) : i+1+(g.get j).1 ≤ 34 := by
    have bound : ∀ r ∈ Cover.triples, ∀ z ∈ r, z.1 ≤ 1 := by decide
    have b := bound g (List.mem_toFinset.mp m) _ (List.get_mem g j)
    omega
  unfold roleQuote threeFront
  split
  next fit =>
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (frontCap k y i hi _ _ (by omega) last) (by positivity)
  next => simp
#print axioms earlyThree
end

variable (k : Fin 3) {n : ℕ} (x : Ticket)
theorem siteNarrow (t : ℕ) (ht : t≤44) :
    ((Event.path k x).site t).val < Event.width k * 2^t := by
  rw [←drawSite k _ _ ht,initialPosition]
  exact (Nat.mod_le _ _).trans_lt (initialLimit k _ _)

theorem narrowEdge (y : Ticket) (j : ℕ) (hj : j<44)
    (small : Event.width k * 2^(j+1) ≤ 2049) (b c : Bool)
    (e : step ((Event.path k y).site j) b = step ((Event.path k x).site j) c) :
    (Event.path k y).site j=(Event.path k x).site j := by
  have f := siteNarrow k x j hj.le
  have g := siteNarrow k y j hj.le
  rw [pow_succ,←mul_assoc] at small
  have h := congrArg Fin.val e
  apply Fin.ext
  cases b <;> cases c <;> simp [step] at h <;> omega

theorem narrowFollow (y : Ticket) (t : ℕ) (ht : t≤44)
    (small : Event.width k * 2^t ≤ 2049)
    (e : (Event.path k y).site t=(Event.path k x).site t) : follows k x y t := by
  induction t with
  | zero => intro j h;simpa [show j=0 by omega] using e
  | succ t ih =>
    have p := e
    rw [Path.follows,Path.follows] at p
    have f := narrowEdge k x y t (by omega) small _ _ p
    have r := ih (by omega) (by rw [pow_succ,←mul_assoc] at small;omega) f
    intro j h
    rcases eq_or_lt_of_le h with a|a
    · exact a.symm ▸ e
    exact r j (by omega)

theorem narrowDirect (b : Bucket n) (j : ℕ) (hj : j<44)
    (small : Event.width k * 2^(j+1) ≤ 1024)
    (e : Immediate (Event.tapes k b) (Event.path k x) j) :
    Direct (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) j := by
  by_contra miss
  obtain ⟨a,d⟩ := e false
  have r := alternativePair (Event.tapes k b) (Event.path k x)
    (fun q => miss (Or.inl ⟨a,q⟩)) d
  have g := (siteNarrow k (b a) (j+1) hj).trans_le small
  have f := siteNarrow k x j hj.le
  rw [pow_succ,←mul_assoc] at small
  have sib : (Sibling (Event.path k x) j).val < 1024 := by
    unfold Sibling step
    apply lt_of_le_of_lt (Nat.mod_le _ _)
    cases (Event.path k x).dir j <;> simp <;> omega
  change Geometry.same ((Event.path k (b a)).site (j+1)).val
    ((Sibling (Event.path k x) j).val+(1024:ℤ)+0) at r
  unfold Geometry.same at r
  omega
#print axioms narrowDirect
end

variable (k : Fin 3) {n : ℕ} (x : Ticket)
theorem earlierSurvivor (b : Bucket n) {j i : ℕ}
    (e : First (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) i)
    (early : j < i) (small : Event.width k * 2^(j+1) ≤ 1024) :
    ∃ a, follows k x (b a) j ∧ (Event.turn (b a) j ≠ Event.turn x j ∨
      Event.digits x j ≤ Event.digits (b a) j) := by
  have l := e.1
  have hj : j<44 := by omega
  have dir := (e.2.2.2 j early).elim id (narrowDirect k x b j hj small)
  have p : Event.width k * 2^j ≤ 2049 := by rw [pow_succ,←mul_assoc] at small;omega
  rcases dir with ⟨a,d⟩|⟨a,d,u⟩
  · change (Event.path k (b a)).site (j+1)=_ at d
    rw [Path.follows] at d
    have v := narrowEdge k x (b a) j hj (by omega) _ _ d
    refine ⟨a,narrowFollow k x _ _ hj.le p v,Or.inl ?_⟩
    unfold Sibling at d
    rw [v] at d
    have w := stepChoice d
    change Event.turn (b a) j= !(Event.turn x j) at w
    simp [w]
  have v := narrowEdge k x (b a) j hj (by omega) _ _ d
  exact ⟨a,narrowFollow k x _ _ hj.le p v,Or.inr u⟩

theorem firstSurvival (i j : ℕ) (early : j < i) (small : Event.width k * 2^(j+1) ≤ 1024)
    (hi : i<44) :
    priceBoxes (firstRule k n x i hi).yes ≤ n * (1 / ((Event.width k:ℚ)*2^j)) := by
  rw [←(firstRule k n x i hi).pass.total]
  let B := fun (a : Fin n) (b : Bucket n) => follows k x (b a) j
  refine le_trans (bucketUnion _ univ B (fun _ => 1/((Event.width k:ℚ)*2^j)) ?_ ?_) ?_
  · intro b e
    obtain ⟨a,u,_⟩ := earlierSurvivor k x b e early small
    exact ⟨a,mem_univ _,u⟩
  · intro a _
    let H : Box n := fun c y => c=a → follows k x y j
    have z : B a=history H := by funext b;simp [B,history,H]
    rw [z,historyProb,prod_eq_single a]
    · simpa [H] using followMass k x j (by omega)
    · intro c _ ne
      simp [H,ne,probability,Masks.ind,avgConst]
    simp
  simp
#print axioms firstSurvival
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
