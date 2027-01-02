import Uniform2754OutsideTripleRepairGreedy
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length
open Finset Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
section
variable {k : Fin 3} {t n z w q : ℕ} {a : Bucket n} {r : Ticket}
    {i : Fin n} {l : ℤ} {S : Finset (Fin n)}

def cells (k : Fin 3) (t : ℕ) (r x : Ticket) : Finset ℤ :=
  (Ico (0:ℤ) 1024).filter fun y =>
    ∃ c b : ℕ, c < 10 ∧ b < 2^c ∧ At k t r (c,b) x ∧ FrameOf.covers c b 10 y

def Need (k : Fin 3) (t : ℕ) (r : Ticket) (a : Bucket n)
    (S : Finset (Fin n)) (l : ℤ) (w : ℕ) :=
    ∀ y, l ≤ y → y < l+w → (firstFrame k r t).blocked (Event.tapes k a) (t+1) 10 y →
      ∃ i ∈ S, y ∈ cells k t r (a i)

theorem footprint {c b : ℕ} {x : Ticket} (hc : c < 10) (hb : b < 2^c)
    (hit : At k t r (c,b) x) (y : ℤ) (hy : y ∈ cells k t r x) :
    FrameOf.covers c b 10 y := by
  obtain ⟨d,e,hd,he,u,v⟩ := (mem_filter.mp hy).2
  let a : Bucket 1 := fun _ => x
  have eq := one (a:=a) (h:=0) ((mem_tokens (c,b)).mpr ⟨hc,hb.le⟩)
    ((mem_tokens (d,e)).mpr ⟨hd,he.le⟩) hit u
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact v

theorem width {c b : ℕ} {x : Ticket} (hc : c < 10) (hb : b < 2^c)
    (hit : At k t r (c,b) x) :
    (cells k t r x).card ≤ 2^(10-c) := by
  let A := Ico ((2*(b:ℤ)-1)*size (10-c-1)) ((2*(b:ℤ)+1)*size (10-c-1))
  have sub : cells k t r x ⊆ A := fun y hy => mem_Ico.mpr (footprint hc hb hit y hy)
  refine (card_le_card sub).trans ?_
  unfold A
  rw [Int.card_Ico]
  have eq : (2*(b:ℤ)+1)*size (10-c-1) - (2*b-1)*size (10-c-1) =
      2*size (10-c-1) := by ring
  rw [eq,←size_succ,Nat.sub_add_cancel (show 1 ≤ 10-c by omega)]
  simp [size]

theorem initial (ht : t≤35) (lo : 0 ≤ l) (hi : l+w ≤ 1024)
    (away : ∀ c < 10, ∀ i, At k t r (c,2^c) (a i) →
      l+w ≤ (2*size c-1)*size (10-c-1)) :
    Need k t r a univ l w := by
  rintro y yl yu ⟨c,hc,x,i,m,e⟩
  have ex : (x.toNat:ℤ)=x := Int.toNat_of_nonneg m.1
  have lim : x.toNat ≤ 2^c := by
    have h : (x.toNat:ℤ) ≤ size c := ex.symm ▸ m.2.1
    unfold size at h
    exact_mod_cast h
  have h : At k t r (c,x.toNat) (a i) :=
    ⟨by change t+1+c ≤ 45;omega,originAge m,by dsimp;rw [ex];exact m.2.2⟩
  have less : x.toNat < 2^c := by
    by_contra! bad
    have eq := le_antisymm lim bad
    rw [eq] at h ex
    have v : x = size c := by unfold size;rw [←ex,Nat.cast_pow,Nat.cast_ofNat]
    rw [v] at e
    exact (yu.trans_le (away c hc i h)).not_ge e.1
  exact ⟨i,mem_univ _,mem_filter.mpr ⟨mem_Ico.mpr ⟨lo.trans yl,yu.trans_le hi⟩,
    c,x.toNat,hc,less,h,by rw [ex];exact e⟩⟩

theorem mass (d : repair t k n a r) (ht : t≤35) (hn : n≤q) (valid : Wave.valid q z)
    (lo : 0 ≤ l) (hi : l+w ≤ 1024) (cover : Need k t r a S l w) :
    w - Wave.window q z (35-t) w ≤ ∑ i ∈ S, (cells k t r (a i)).card := by
  let D := Ico l (l+w)
  let B := S.biUnion fun i => cells k t r (a i)
  let f := firstFrame k r t
  let p := Event.tapes k a
  have joined : Joined p (45-t) (t+1) f.site := d.1.resolve_right (fun e => d.2 (Or.inr e))
  have miss : ¬Visited p (t+1) f.site := fun e => d.2 (Or.inl e)
  have openCount : (D \ B).card ≤ Wave.window q z (35-t) w := by
    rw [show 35-t=46-(t+1+10) by omega]
    apply Wave.vacancies (p:=p) (f:=f) (l:=l) (h:=10) (t:=t+1)
      ((Fintype.card_fin n).le.trans hn) valid (by omega) (by omega) (by omega)
    · exact sdiff_subset
    intro y hy
    obtain ⟨h,ne⟩ := mem_sdiff.mp hy
    obtain ⟨yl,yu⟩ := mem_Ico.mp h
    rw [show 46-(t+1)=45-t by omega]
    apply (f.frontier p (t+1) joined miss 10 (by omega) y (lo.trans yl)
      (yu.trans_le hi)).resolve_left
    exact fun b => ne (mem_biUnion.mpr (cover y yl yu b))
  have sub : D ⊆ (D \ B) ∪ B := fun x hx => by
    by_cases b : x ∈ B
    · exact mem_union.mpr (Or.inr b)
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx,b⟩))
  have h := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add openCount
    (card_biUnion_le (s:=S) (t:=fun i => cells k t r (a i)))))
  have sizeD : D.card = w := by simp [D]
  omega

#print axioms initial
#print axioms mass
end

variable {k : Fin 3} {t n d c s m : ℕ} {a : Bucket n} {r x : Ticket}
    {i : Fin n} {S : Finset (Fin n)}

def usable (k : Fin 3) (t : ℕ) (r x : Ticket) (c : ℕ) :=
  c < 10 ∧ ∃ b < 2^c, At k t r (c,b) x

def amount (k : Fin 3) (t : ℕ) (r x : Ticket) (d : ℕ) :=
  if ∃ c, d ≤ c ∧ usable k t r x c then (cells k t r x).card else 0

def pool (k : Fin 3) (t : ℕ) (r : Ticket) (a : Bucket n) (S : Finset (Fin n)) (d : ℕ) :=
  ∑ i ∈ S, amount k t r (a i) d

theorem zeroCut (k : Fin 3) (t : ℕ) (r x : Ticket) :
    amount k t r x 0 = (cells k t r x).card := by
  unfold amount
  split
  · rfl
  rename_i neg
  symm
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨c,b,hc,hb,u,_⟩ := (mem_filter.mp hy).2
  exact neg ⟨c,Nat.zero_le _,hc,b,hb,u⟩

theorem delete (iS : i ∈ S) (h : m ≤ pool k t r a S d) (hit : usable k t r (a i) c) :
    m-2^(10-c) ≤ pool k t r a (S.erase i) d := by
  obtain ⟨hc,b,hb,e⟩ := hit
  have hw := width hc hb e
  have p : amount k t r (a i) d ≤ 2^(10-c) := by unfold amount;split <;> omega
  have u : pool k t r a (S.erase i) d + amount k t r (a i) d = pool k t r a S d :=
    sum_erase_add _ _ iS
  omega

theorem splitDepth (h : m ≤ pool k t r a S d) :
    m ≤ pool k t r a S (d+1) ∨
    ∃ i ∈ S, usable k t r (a i) d ∧ m-2^(10-d) ≤ pool k t r a (S.erase i) d := by
  by_cases ex : ∃ i ∈ S, usable k t r (a i) d
  · obtain ⟨i,hi,hit⟩ := ex
    exact Or.inr ⟨i,hi,hit,delete hi h hit⟩
  left
  refine h.trans (sum_le_sum fun i hi => ?_)
  unfold amount
  split
  · rename_i pos
    obtain ⟨c,l,u⟩ := pos
    have ne : d ≠ c := fun eq => ex ⟨i,hi,eq.symm ▸ u⟩
    rw [if_pos (show ∃ j, d+1≤j ∧ usable k t r (a i) j from ⟨c,by omega,u⟩)]
  · exact Nat.zero_le _

theorem shift {ι : Type} {U : Finset ι} {f : ι → ℕ} (h : m ≤ ∑ i ∈ U, f i) (s : ℕ) :
    m-U.card*s ≤ ∑ i ∈ U, (min m (f i)-s) := by
  have p : m ≤ ∑ i ∈ U, min m (f i) := by
    by_cases ex : ∃ i ∈ U, m ≤ f i
    · obtain ⟨i,hi,hf⟩ := ex
      have l := single_le_sum (f:=fun j => min m (f j)) (fun _ _ => Nat.zero_le _) hi
      simpa only [min_eq_left hf] using l
    refine h.trans (sum_le_sum fun i hi => ?_)
    exact le_min (by by_contra! bad; exact ex ⟨i,hi,bad.le⟩) le_rfl
  have u : (∑ i ∈ U, min m (f i)) ≤ ∑ i ∈ U, (min m (f i)-s+s) :=
    sum_le_sum fun i hi => by omega
  rw [sum_add_distrib,sum_const,smul_eq_mul] at u
  omega

def fire (k : Fin 3) (t : ℕ) (r : Ticket) (a : Bucket n) (S : Finset (Fin n))
    (d m s : ℕ) (i : Fin n) (c : ℕ) :=
  if usable k t r (a i) c ∧ m-2^(10-c) ≤ pool k t r a (S.erase i) d then
    min m (2^(10-c))-s else 0

theorem sieve (h : m ≤ pool k t r a S d) (lo : 2 ≤ s) :
    m-S.card*s ≤ ∑ i ∈ S, ∑ c ∈ Ico d 9, fire k t r a S d m s i c := by
  refine (shift (f:=fun i => amount k t r (a i) d) h s).trans ?_
  apply sum_le_sum
  intro i hi
  unfold amount
  split
  · rename_i pos
    obtain ⟨c,l,hit⟩ := pos
    have cap : (cells k t r (a i)).card ≤ 2^(10-c) := by
      obtain ⟨hc,b,hb,e⟩ := hit
      exact width hc hb e
    by_cases small : c<9
    · have mem := mem_Ico.mpr ⟨l,small⟩
      refine le_trans ?_ (single_le_sum (f:=fire k t r a S d m s i)
        (fun _ _ => Nat.zero_le _) mem)
      unfold fire
      rw [if_pos ⟨hit,delete hi h hit⟩]
      omega
    have nine : c=9 := by have := hit.1;omega
    rw [nine] at cap
    change (cells k t r (a i)).card ≤ 2 at cap
    omega
  · simp

#print axioms splitDepth
#print axioms sieve
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length
