import Uniform2754OrdinaryHistoryTriple
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
section
open scoped Classical
abbrev Column := ℕ × ℕ × ℕ

def below (v w : Column) := v.1 ≤ w.1 ∧ v.2.1 ≤ w.2.1 ∧ v.2.2 ≤ w.2.2

def under (v : Column) (L : List Column) := ∃ w ∈ L,below v w

def hit (x n y : ℕ) := ((univ.filter fun u : Fin (2^n) =>
    (x*2^n+u.val)%2049 = y).card : ℚ) / 2^n

def price (x n y : ℕ) :=
  if (y+2049-(x*2^n)%2049)%2049 < 2^n then 2^(11-n) else 0

theorem pointFee (x n y : ℕ) : hit x n y ≤ (price x n y:ℚ)/2048 := by
  unfold price hit
  split
  · have sizeBound : 2^n ≤ 2048 * 2^(n-11) := by
      rw [show 2048 = (2:ℕ)^11 by decide,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have count : (univ.filter fun u : Fin (2^n) =>
        (x*2^n+u.val)%2049 = y).card ≤ 2^(n-11) := by
      refine le_trans (b:=(range (2^(n-11))).card) ?_ (card_range _).le
      apply card_le_card_of_injOn (fun u => u.val/2048)
      · intro i _
        exact mem_range.mpr (by dsimp;omega)
      · intro i hi l hl eq
        have z := (mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm
        change i.val/2048=l.val/2048 at eq
        apply Fin.ext
        omega
    refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr count) (by positivity)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    norm_cast
    rw [show 2048 = (2:ℕ)^11 by decide,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rename_i h
  have e : (univ.filter fun u : Fin (2^n) => (x*2^n+u.val)%2049 = y) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro u _ a
    have eq : (y+2049-(x*2^n)%2049)%2049 = u.val%2049 := by omega
    exact h (by rw [eq];exact lt_of_le_of_lt (Nat.mod_le _ _) u.isLt)
  simp [e]

def profile (a c d bit y : ℕ) : Column :=
  (price 1024 (d-a) y,price 1025 (d-1) y,price ((1024+2^c)*2+bit) (d-c-1) y)

def valid (a c : ℕ) := a ≤ 1 ∧ c ≤ 1 ∧ 1 ≤ a+c

def terminal (c : ℕ) : Column := (1,1,1+c)

theorem late {a c d : ℕ} (h : valid a c) (hd : 12 ≤ d) (bit y : ℕ) :
    below (profile a c d bit y) (terminal c) := by
  unfold valid at h
  unfold below profile terminal price
  have e : 11-(d-a) = 0 := by omega
  have r : 11-(d-1) = 0 := by omega
  have v : 2^(11-(d-c-1)) ≤ 1+c := by
    rcases show 11-(d-c-1)=0 ∨ 11-(d-c-1)=1 ∧ c=1 by omega with w|⟨w,z⟩ <;> simp_all
  simp only [e,r,pow_zero]
  split_ifs <;> omega

theorem mature {a c d : ℕ} (h : valid a c) (hd : 13 ≤ d) (bit y : ℕ) :
    below (profile a c d bit y) (1,1,1) := by
  unfold valid at h
  unfold below profile price
  simp only [show 11-(d-a)=0 by omega,show 11-(d-1)=0 by omega,show 11-(d-c-1)=0 by omega,pow_zero]
  split_ifs <;> omega
#print axioms pointFee
#print axioms late
#print axioms mature
end

section
open scoped Classical
section
def choices (a c d : ℕ) : List Column :=
  match a,c,d with
  | 0,1,9 => [(1,0,4),(4,0,0),(1,1,2),(2,4,0),(0,0,8)]
  | 0,1,10 => [(1,0,4),(1,1,2),(2,4,0),(0,0,8)]
  | 0,1,11 => [(1,0,4),(1,2,0),(1,1,2)]
  | 0,1,12 => [(1,1,2)]
  | 0,1,13 => [(1,1,1)]
  | 1,0,9 => [(2,0,2),(0,4,4),(1,1,1),(8,0,0)]
  | 1,0,10 => [(2,0,2),(0,4,4),(4,0,0),(1,1,1)]
  | 1,0,11 => [(2,0,2),(0,2,2),(1,1,1)]
  | 1,0,12 => [(1,1,1)]
  | 1,0,13 => [(1,1,1)]
  | 1,1,9 => [(0,4,0),(1,1,2),(2,0,4),(0,0,8),(8,0,0)]
  | 1,1,10 => [(0,4,0),(4,0,0),(1,1,2),(2,0,4),(0,0,8)]
  | 1,1,11 => [(0,2,0),(1,1,2),(2,0,4)]
  | 1,1,12 => [(1,1,2)]
  | 1,1,13 => [(1,1,1)]
  | _,_,_ => []

theorem withHead {v w : Column} {L : List Column} :
    under v (w::L) ↔ below v w ∨ under v L := by
  simp only [under,List.mem_cons]
  constructor
  · rintro ⟨x,h|h,e⟩
    · exact Or.inl (h ▸ e)
    exact Or.inr ⟨x,h,e⟩
  rintro (h|⟨x,h,e⟩)
  · exact ⟨w,Or.inl rfl,h⟩
  exact ⟨x,Or.inr h,e⟩

theorem zero {v : Column} : ¬under v [] := by simp [under]

theorem fee0110 (bit y : ℕ) (hb : bit ≤ 1) (hy : y < 2049) :
    under (profile 0 1 10 bit y) (choices 0 1 10) := by
  rcases show bit=0 ∨ bit=1 by omega with rfl|rfl <;>
    simp only [choices,withHead,zero,or_false,profile,below,price] <;>
    norm_num <;> split_ifs <;> first | omega | norm_num

theorem fee0111 (bit y : ℕ) (hb : bit ≤ 1) (hy : y < 2049) :
    under (profile 0 1 11 bit y) (choices 0 1 11) := by
  rcases show bit=0 ∨ bit=1 by omega with rfl|rfl <;>
    simp only [choices,withHead,zero,or_false,profile,below,price] <;>
    norm_num <;> split_ifs <;> first | omega | norm_num

theorem fee1010 (bit y : ℕ) (hb : bit ≤ 1) (hy : y < 2049) :
    under (profile 1 0 10 bit y) (choices 1 0 10) := by
  rcases show bit=0 ∨ bit=1 by omega with rfl|rfl <;>
    simp only [choices,withHead,zero,or_false,profile,below,price] <;>
    norm_num <;> split_ifs <;> first | omega | norm_num

theorem fee1011 (bit y : ℕ) (hb : bit ≤ 1) (hy : y < 2049) :
    under (profile 1 0 11 bit y) (choices 1 0 11) := by
  rcases show bit=0 ∨ bit=1 by omega with rfl|rfl <;>
    simp only [choices,withHead,zero,or_false,profile,below,price] <;>
    norm_num <;> split_ifs <;> first | omega | norm_num

theorem fee1110 (bit y : ℕ) (hb : bit ≤ 1) (hy : y < 2049) :
    under (profile 1 1 10 bit y) (choices 1 1 10) := by
  rcases show bit=0 ∨ bit=1 by omega with rfl|rfl <;>
    simp only [choices,withHead,zero,or_false,profile,below,price] <;>
    norm_num <;> split_ifs <;> first | omega | norm_num

theorem fee1111 (bit y : ℕ) (hb : bit ≤ 1) (hy : y < 2049) :
    under (profile 1 1 11 bit y) (choices 1 1 11) := by
  rcases show bit=0 ∨ bit=1 by omega with rfl|rfl <;>
    simp only [choices,withHead,zero,or_false,profile,below,price] <;>
    norm_num <;> split_ifs <;> first | omega | norm_num

theorem jointEarly {a c d bit y : ℕ} (shape : valid a c) (t : d=10 ∨ d=11)
    (hb : bit ≤ 1) (hy : y < 2049) : under (profile a c d bit y) (choices a c d) := by
  have e : (a=0 ∧ c=1) ∨ (a=1 ∧ c=0) ∨ (a=1 ∧ c=1) := by unfold valid at shape;omega
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases t with rfl|rfl
  · exact fee0110 _ _ hb hy
  · exact fee0111 _ _ hb hy
  · exact fee1010 _ _ hb hy
  · exact fee1011 _ _ hb hy
  · exact fee1110 _ _ hb hy
  · exact fee1111 _ _ hb hy

#print axioms jointEarly

end

section
/-- Actual continuation or its alternate interval, before modular wrap. -/
def window (d y : ℕ) :=
  (2^d ≤ y ∧ y < 2^(d+1)) ∨ (1024+2^d ≤ y ∧ y ≤ 1024+2^(d+1))

theorem noFar {a d y : ℕ} (ha : a ≤ 1) (lo : 2 ≤ d) (hi : d ≤ 8) (w : window d y) :
    price 1024 (d-a) y = 0 := by
  unfold window at w
  unfold price
  apply if_neg
  rcases show a=0 ∨ a=1 by omega with rfl|rfl <;> interval_cases d <;> norm_num at w ⊢ <;> omega

theorem noMiddle {d y : ℕ} (lo : 2 ≤ d) (hi : d ≤ 9) (w : window d y) :
    price 1025 (d-1) y = 0 := by
  unfold window at w
  unfold price
  apply if_neg
  interval_cases d <;> norm_num at w ⊢ <;> omega

theorem noNear {c d y : ℕ} (hc : c ≤ 1) (lo : 2 ≤ d) (hi : d ≤ 9) (w : window d y) :
    price ((1024+2^c)*2+0) (d-c-1) y = 0 := by
  unfold window at w
  unfold price
  apply if_neg
  rcases show c=0 ∨ c=1 by omega with rfl|rfl <;> interval_cases d <;> norm_num at w ⊢ <;> omega

theorem calendar {a c d y : ℕ} (h : valid a c) (lo : 2 ≤ d) (hi : d ≤ 9) (w : window d y) :
    below (profile a c d 0 y) (if d=9 then (4*2^a,0,0) else (0,0,0)) := by
  unfold profile
  rw [noMiddle lo hi w,noNear h.2.1 lo hi w]
  split
  · rename_i e
    subst d
    rcases show a=0 ∨ a=1 by have := h.1; omega with rfl|rfl <;>
      unfold below price <;> split <;> norm_num
  rw [noFar h.1 lo (by omega) w]
  simp [below]

#print axioms calendar
end

def dominates (v w : Column) := decide (v.1 ≤ w.1 ∧ v.2.1 ≤ w.2.1 ∧ v.2.2 ≤ w.2.2)
def accepts (v : Column) (L : List Column) := L.any (dominates v)

theorem menuChecks : ∀ a c : Fin 2,1 ≤ a.val+c.val →
    (accepts (4*2^a.val,0,0) (choices a.val c.val 9) = true ∧
    accepts (terminal c.val) (choices a.val c.val 12) = true ∧
    accepts (1,1,1) (choices a.val c.val 13) = true ∧
    ∀ i j : Fin 5,i.val ≤ j.val →
      (choices a.val c.val (j.val+9)).all
        (fun v => accepts v (choices a.val c.val (i.val+9))) = true) := by decide +kernel

theorem extend {v w : Column} {L : List Column} (h : below v w) (e : accepts w L = true) :
    under v L := by
  obtain ⟨x,hx,p⟩ := List.any_eq_true.mp e
  have q := of_decide_eq_true p
  exact ⟨x,hx,h.1.trans q.1,h.2.1.trans q.2.1,h.2.2.trans q.2.2⟩

def clip (d : ℕ) := max 9 (min 13 d)

theorem earlier {a c i j : ℕ} {v : Column} (h : valid a c) (t : i ≤ j)
    (e : under v (choices a c (clip j))) : under v (choices a c (clip i)) := by
  obtain ⟨w,hw,p⟩ := e
  have s := (menuChecks ⟨a,by have := h.1;omega⟩ ⟨c,by have := h.2.1;omega⟩ h.2.2).2.2.2
    ⟨clip i-9,by unfold clip;omega⟩ ⟨clip j-9,by unfold clip;omega⟩
    (by dsimp;unfold clip;omega)
  simp only [show clip i-9+9=clip i by unfold clip;omega,
    show clip j-9+9=clip j by unfold clip;omega] at s
  exact extend p (List.all_eq_true.mp s _ hw)

def legal (d bit y : ℕ) :=
  2 ≤ d ∧ bit ≤ 1 ∧ y < 2049 ∧ (d ≤ 9 → bit=0 ∧ window d y)

theorem menuPoint {a c d bit y age : ℕ} (h : valid a c) (lo : age ≤ d) (l : legal d bit y) :
    under (profile a c d bit y) (choices a c (clip age)) := by
  have p := menuChecks ⟨a,by have := h.1;omega⟩ ⟨c,by have := h.2.1;omega⟩ h.2.2
  apply earlier h lo
  by_cases q : d ≤ 9
  · rw [show clip d = 9 by unfold clip;omega]
    obtain ⟨rfl,v⟩ := l.2.2.2 q
    apply extend _ p.1
    have k := calendar h l.1 q v
    split at k
    · exact k
    unfold below at k ⊢
    exact ⟨k.1.trans (Nat.zero_le _),k.2.1,k.2.2⟩
  by_cases r : d ≤ 11
  · rw [show clip d = d by unfold clip;omega]
    exact jointEarly h (by omega) l.2.1 l.2.2.1
  by_cases s : d=12
  · rw [show clip d = 12 by unfold clip;omega]
    exact extend (late h s.ge _ _) p.2.1
  rw [show clip d = 13 by unfold clip;omega]
  exact extend (mature h (by omega) _ _) p.2.2.1

#print axioms menuPoint
end

def peak (L : List Column) (f : Column → ℕ) := (L.map f).foldr max 0

theorem peakGe {v : Column} {L : List Column} (h : v ∈ L) (f : Column → ℕ) :
    f v ≤ peak L f := by
  induction L with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact le_max_left _ _
    exact (ih h).trans (le_max_right _ _)

def single (x : Column) := x.1+x.2.1+x.2.2

def pair (x y : Column) :=
  x.1*(y.2.1+y.2.2)+x.2.1*(y.1+y.2.2)+x.2.2*(y.1+y.2.1)

def permanent (x y z : Column) :=
  x.1*(y.2.1*z.2.2+y.2.2*z.2.1)+x.2.1*(y.1*z.2.2+y.2.2*z.1)+x.2.2*(y.1*z.2.1+y.2.1*z.1)

def top (a c : ℕ) : List ℕ → ℕ
  | [] => 1
  | [i] => peak (choices a c (clip i)) single
  | [i,j] => peak (choices a c (clip i)) fun x =>
      peak (choices a c (clip j)) (pair x)
  | [i,j,k] => peak (choices a c (clip i)) fun x =>
      peak (choices a c (clip j)) fun y =>
      peak (choices a c (clip k)) (permanent x y)
  | _ => 0

theorem fee1 {a c i : ℕ} {x : Column} (hx : under x (choices a c (clip i))) :
    single x ≤ top a c [i] := by
  obtain ⟨u,hu,h1,h2,h3⟩ := hx
  apply le_trans _ (peakGe hu single)
  unfold single
  omega

theorem fee2 {a c i j : ℕ} {x y : Column} (hx : under x (choices a c (clip i)))
    (hy : under y (choices a c (clip j))) :
    pair x y ≤ top a c [i,j] := by
  obtain ⟨u,hu,h1,h2,h3⟩ := hx
  obtain ⟨v,hv,k1,k2,k3⟩ := hy
  unfold top
  apply le_trans _ (peakGe hu _)
  apply le_trans _ (peakGe hv _)
  unfold pair
  gcongr

theorem fee3 {a c i j k : ℕ} {x y z : Column} (hx : under x (choices a c (clip i)))
    (hy : under y (choices a c (clip j))) (hz : under z (choices a c (clip k))) :
    permanent x y z ≤ top a c [i,j,k] := by
  obtain ⟨u,hu,h1,h2,h3⟩ := hx
  obtain ⟨v,hv,k1,k2,k3⟩ := hy
  obtain ⟨w,hw,r1,r2,r3⟩ := hz
  unfold top
  apply le_trans _ (peakGe hu _)
  apply le_trans _ (peakGe hv _)
  apply le_trans _ (peakGe hw _)
  unfold permanent
  gcongr

def calendarSlots (lag i j k : ℕ) :=
  List.replicate i (lag+4) ++ List.replicate j (lag+8) ++ List.replicate k (lag+12)

def coefficient (a c lag i j k : ℕ) : ℚ :=
  (top a c (calendarSlots lag i j k) : ℚ) /
    (2048^(i+j+k) * i.factorial * j.factorial * k.factorial)

#print axioms fee1
#print axioms fee2
#print axioms fee3
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
