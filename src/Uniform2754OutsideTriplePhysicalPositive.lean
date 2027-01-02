import Uniform2754OutsideTriplePhysicalDelay
import Uniform2754OrdinaryHistoryPositive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
open Finset Contacts Cover Batch Paths
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
section
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
section
def Inside (f : FrameOf) (d : ℕ) (z : Site) :=
  ∃ x : ℕ,2^d ≤ x ∧ x < 2^(d+1) ∧ f.atSite d z x

variable {j n d : ℕ} {k i : Fin 3} {r : Ticket} {a : Bucket n} {v : Names n}
    {f : FrameOf} {z u : Site}

theorem Inside.child (h : Inside f d z) (b : Bool) : Inside f (d+1) (step z b) := by
  obtain ⟨x,lo,hi,h⟩ := h
  have g := f.stepSite h (f.turnBit b)
  rw [unturn] at g
  refine ⟨2*x+(f.turnBit b).toNat,?_,?_,by push_cast;exact g⟩
  · rw [pow_succ];omega
  rw [pow_succ _ (d+1)]
  have : (f.turnBit b).toNat ≤ 1 := by cases f.turnBit b <;> decide
  omega

theorem siblingInside (hd : 1 ≤ d) :
    Inside (firstFrame k r j) d (Sibling (Event.path k r) (j+d)) := by
  obtain _|e := d
  · omega
  rw [show j+(e+1)=j+1+e by omega,Sibling]
  apply Inside.child
  exact cone (anchor k r j) e

theorem Inside.other (h : Inside f d z) (b : Bool)
    (p : Pair u (step z b)) (ne : u ≠ z) :
    ∃ y : ℕ, alternate d y ∧ f.atSite d u y := by
  obtain ⟨x,lo,hi,h⟩ := h
  obtain ⟨c,e⟩ : ∃ c, step u c = step z b := by
    rcases p with p|p
    · exact ⟨false,p.symm⟩
    exact ⟨true,p.symm⟩
  have q := f.otherSite h (f.turnBit b) c ne (by rw [unturn];exact e)
  refine ⟨1024+(x+(f.turnBit b).toNat),?_,by push_cast;exact q⟩
  have : (f.turnBit b).toNat ≤ 1 := by cases f.turnBit b <;> decide
  unfold Physical.alternate
  omega

def Inward (j : ℕ) (k : Fin 3) (a : Bucket n) (r : Ticket) (v : Names n) (i : Fin 3) :=
  i=2 ∧ bit j k r v.1 (fun i => a (v.2 i)) = true

theorem earlyPair (h : pins j k a r v)
    (inside : Inside (firstFrame k r j) d z)
    (lo : 2 ≤ d) (hi : d ≤ 9) (exceptFar : d = 9 → i ≠ 0) (b : Bool) :
    Pair ((Event.path k (a (v.2 i))).site (j+1+d)) (step z b) ↔
      Inward j k a r v i ∧ (Event.path k (a (v.2 i))).site (j+1+d) = z := by
  constructor
  · intro p
    have eq : (Event.path k (a (v.2 i))).site (j+1+d) = z := by
      by_contra ne
      obtain ⟨y,hw,q⟩ := inside.other b p ne
      obtain ⟨e,t⟩|⟨_,_,no⟩ := windowDelay (i:=i) h lo hi (Or.inr hw) q
      · exact exceptFar t e
      exact no hw
    obtain ⟨x,l,u,m⟩ := inside
    rw [←eq] at m
    obtain ⟨e,t⟩|⟨e,t,_⟩ := windowDelay (i:=i) h lo hi (Or.inl ⟨l,u⟩) m
    · exact (exceptFar t e).elim
    exact ⟨⟨e,t⟩,eq⟩
  rintro ⟨_,eq⟩
  rw [eq]
  exact pairStep z b

def descend : List Bool → Site → Site
  | [],z => z
  | b::bs,z => descend bs (step z b)

def visitsBranch (p : Path) : List Bool → ℕ → Site → Prop
  | [],_,_ => False
  | b::bs,t,z => p.site t=z ∨ visitsBranch p bs (t+1) (step z b)

/-- Split only at nodes inside the continuing cone. A possible exact visit
by the inward near label is kept, as is the entire unscreened tail. -/
theorem earlyBranch (h : pins j k a r v) (pre post : List Bool)
    (inside : Inside (firstFrame k r j) d z) (lo : 2 ≤ d)
    (hi : d+pre.length ≤ 9) :
    branchHit (solo k (a (v.2 i))) () (pre++post) (j+1+d) z ↔
    (Inward j k a r v i ∧ visitsBranch (Event.path k (a (v.2 i))) pre (j+1+d) z) ∨
      branchHit (solo k (a (v.2 i))) () post (j+1+d+pre.length) (descend pre z) := by
  induction pre generalizing d z with
  | nil => simp [visitsBranch,descend]
  | cons b bs ih =>
    rw [List.length_cons] at hi
    rw [List.cons_append,branchHit,visitsBranch,descend,List.length_cons,
      show j+1+d+(bs.length+1)=j+1+(d+1)+bs.length by omega,
      show j+1+d+1=j+1+(d+1) by omega,ih (inside.child b) (by omega) (by omega)]
    change Pair ((Event.path k (a (v.2 i))).site (j+1+d)) (step z b) ∨ _ ↔ _
    rw [earlyPair h inside lo (by omega) (by omega) b,and_or_left,or_assoc]

theorem siblingBranch (h : pins j k a r v) (pre post : List Bool)
    (lo : 2 ≤ d) (hi : d+pre.length ≤ 9) :
    let z := Sibling (Event.path k r) (j+d)
    branchHit (solo k (a (v.2 i))) () (pre++post) (j+1+d) z ↔
    (Inward j k a r v i ∧ visitsBranch (Event.path k (a (v.2 i))) pre (j+1+d) z) ∨
      branchHit (solo k (a (v.2 i))) () post (j+1+d+pre.length) (descend pre z) :=
  earlyBranch h pre post (siblingInside (by omega)) lo hi

#print axioms earlyPair
#print axioms earlyBranch
#print axioms siblingBranch
end

variable {j n d : ℕ} {k i : Fin 3} {r x : Ticket} {a : Bucket n} {v : Names n}

theorem directInward (h : pins j k a r v) (lo : 3 ≤ d) (hi : d ≤ 8)
    (direct : directBit k r (a (v.2 i)) (j+d)) : Inward j k a r v i := by
  rcases direct with ⟨_,e⟩|⟨_,e,_⟩
  · change (Event.path k (a (v.2 i))).site (j+d+1) = Sibling _ _ at e
    rw [show j+d+1=j+1+d by omega] at e
    refine ((earlyPair (i:=i) h (siblingInside (d:=d) (by omega)) (by omega)
      (by omega) (by omega) false).mp ?_).1
    rw [e];exact pairStep ..
  have t : Inside (firstFrame k r j) (d-1) ((Event.path k r).site (j+1+(d-1))) :=
    cone (anchor k r j) _
  rw [show j+1+(d-1)=j+d by omega] at t
  refine ((earlyPair (i:=i) h t (by omega) (by omega) (by omega)
    (!(Event.path k r).dir (j+d))).mp ?_).1
  rw [show j+1+(d-1)=j+d by omega]
  change step ((Event.path k (a (v.2 i))).site (j+d))
      (!((Event.path k (a (v.2 i))).dir (j+d))) = Sibling _ _ at e
  rw [Sibling] at e
  rw [←e]
  exact pairStep ..

theorem restoreBranch (pre post : List Bool) (t : ℕ) (z : Site)
    (e : visitsBranch (Event.path k x) pre t z ∨
      branchHit (solo k x) () post (t+pre.length) (descend pre z)) :
    branchHit (solo k x) () (pre++post) t z := by
  induction pre generalizing t z with
  | nil => simpa only [visitsBranch,false_or,List.length_nil,Nat.add_zero,descend,List.nil_append] using e
  | cons b bs ih =>
    rw [List.cons_append,branchHit]
    rw [visitsBranch,descend,List.length_cons,show t+(bs.length+1)=t+1+bs.length by omega] at e
    rcases e with (e|e)|e
    · left
      change Pair ((Event.path k x).site t) _
      rw [e]
      exact pairStep ..
    · exact Or.inr (ih _ _ (Or.inl e))
    exact Or.inr (ih _ _ (Or.inr e))

def active (j : ℕ) (k : Fin 3) (r : Ticket) (s i : Fin 3) (x : Ticket) :=
  i=2 ∧ (firstFrame k r j).turnBit ((Event.path k x).dir (j+1+near s)) = true

theorem active_iff : active j k r v.1 i (a (v.2 i)) ↔ Inward j k a r v i := by
  by_cases e : i=2
  · subst i; rfl
  simp [active,Inward,e]

def selected (j : ℕ) (k : Fin 3) (r : Ticket) (s i : Fin 3) (x : Ticket)
    (d : ℕ) (ys : List Bool) :=
  let z := Sibling (Event.path k r) (j+d)
  let pre := ys.take (9-d)
  let post := ys.drop (9-d)
  (active j k r s i x ∧
    (directBit k r x (j+d) ∨ visitsBranch (Event.path k x) pre (j+1+d) z)) ∨
    branchHit (solo k x) () post (j+1+d+pre.length) (descend pre z)

theorem selected_sound {s : Fin 3} {ys : List Bool}
    (e : selected j k r s i x d ys) :
    directBit k r x (j+d) ∨ branchHit (solo k x) () ys (j+d+1) (Sibling (Event.path k r) (j+d)) := by
  rw [show j+d+1=j+1+d by omega]
  have f := restoreBranch (k:=k) (x:=x) (ys.take (9-d)) (ys.drop (9-d)) (j+1+d)
    (Sibling (Event.path k r) (j+d))
  rw [List.take_append_drop] at f
  rcases e with ⟨_,e|e⟩|e
  · exact Or.inl e
  · exact Or.inr (f (Or.inl e))
  exact Or.inr (f (Or.inr e))

theorem selected_complete (h : pins j k a r v) (lo : 3 ≤ d) (hi : d ≤ 8)
    {ys : List Bool} (e : directBit k r (a (v.2 i)) (j+d) ∨
      branchHit (solo k (a (v.2 i))) () ys (j+d+1) (Sibling (Event.path k r) (j+d))) :
    selected j k r v.1 i (a (v.2 i)) d ys := by
  have z := siblingBranch (i:=i) h (ys.take (9-d)) (ys.drop (9-d))
    (by omega : 2 ≤ d) (by rw [List.length_take];omega)
  rw [List.take_append_drop] at z
  rw [show j+d+1=j+1+d by omega] at e
  rcases e with e|e
  · exact Or.inl ⟨active_iff.mpr (directInward h lo hi e),Or.inl e⟩
  rcases z.mp e with ⟨u,b⟩|later
  · exact Or.inl ⟨active_iff.mpr u,Or.inr b⟩
  exact Or.inr later

#print axioms directInward
#print axioms selected_sound
#print axioms selected_complete
end

section
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n j d : ℕ} {k : Fin 3} {r x : Ticket} {a : Bucket n} {v : Names n}
    {h : Fin n} {t : ℕ} {ys : List Bool}

theorem earlyRoot {z : Site} (p : pins j k a r v)
    (bs : List Bool) (inside : Inside (firstFrame k r j) d z) (lo : 2 ≤ d)
    (hi : d+bs.length ≤ 9)
    (hit : visitsBranch (Event.path k (a (v.2 i))) bs (j+1+d) z) :
    (Event.path k (a (v.2 i))).site (j+1+d) = z := by
  induction bs generalizing d z with
  | nil => exact False.elim hit
  | cons b bs ih =>
    rw [List.length_cons] at hi
    rw [visitsBranch] at hit
    rcases hit with hit|hit
    · exact hit
    have e := ih (inside.child b) (by omega) (by omega) hit
    rw [show j+1+(d+1)=j+1+d+1 by omega,Path.follows] at e
    refine ((earlyPair (i:=i) p inside lo (by omega) (by omega) b).mp ?_).2
    rw [←e]
    exact pairStep ..

/-- Every early branch visit already entails a direct root visit. For d=2
the earlier send at age one is kept for all labels. -/
def pruned (j : ℕ) (k : Fin 3) (r : Ticket) (s i : Fin 3) (x : Ticket)
    (d : ℕ) (ys : List Bool) :=
  let z := Sibling (Event.path k r) (j+d)
  let pre := ys.take (9-d)
  let post := ys.drop (9-d)
  ((d=2 ∨ active j k r s i x) ∧ directBit k r x (j+d)) ∨
    branchHit (solo k x) () post (j+1+d+pre.length) (descend pre z)

theorem pruned_sound {s : Fin 3} (e : pruned j k r s i x d ys) :
    directBit k r x (j+d) ∨ branchHit (solo k x) () ys (j+d+1) (Sibling (Event.path k r) (j+d)) := by
  rcases e with ⟨_,h⟩|tail
  · exact Or.inl h
  exact selected_sound (i:=i) (s:=s) (Or.inr tail)

theorem pruned_complete (p : pins j k a r v) (lo : 2 ≤ d) (hi : d ≤ 8)
    (e : directBit k r (a (v.2 i)) (j+d) ∨
      branchHit (solo k (a (v.2 i))) () ys (j+d+1) (Sibling (Event.path k r) (j+d))) :
    pruned j k r v.1 i (a (v.2 i)) d ys := by
  have b := siblingBranch (i:=i) p (ys.take (9-d)) (ys.drop (9-d))
    lo (by rw [List.length_take];omega)
  rw [List.take_append_drop] at b
  rcases e with e|e
  · left
    refine ⟨?_,e⟩
    rcases lo.eq_or_lt with h|h
    · exact Or.inl h.symm
    exact Or.inr (active_iff.mpr (directInward p h hi e))
  rw [show j+d+1=j+1+d by omega] at e
  rcases b.mp e with ⟨q,visit⟩|tail
  · have z := earlyRoot (i:=i) p (ys.take (9-d)) (siblingInside (d:=d) (by omega)) lo
      (by rw [List.length_take];omega) visit
    rw [show j+1+d=j+d+1 by omega] at z
    exact Or.inl ⟨Or.inr (active_iff.mpr q),Or.inl ⟨(),z⟩⟩
  exact Or.inr tail

/-- The special rule looks only at the tested ticket, the target and the
ordered assignment. Earlier, terminal and cover tests remain unchanged. -/
def check (j : ℕ) (k : Fin 3) (r : Ticket) (v : Names n) (h : Fin n) (x : Ticket) :
    Probe → Prop
  | .later t ys =>
    if e : ∃ i,v.2 i=h then
      if 2 ≤ t-j ∧ t-j ≤ 8 then
        j ≤ t ∧ t < 44 ∧ ys.length=45-t ∧ pruned j k r v.1 e.choose x (t-j) ys
      else probe k j r x (.later t ys)
    else probe k j r x (.later t ys)
  | .early t b => probe k j r x (.early t b)
  | .last i => probe k j r x (.last i)
  | .cover z => probe k j r x (.cover z)

theorem check_sound (e : check j k r v h x (.later t ys)) :
    probe k j r x (.later t ys) := by
  rw [check] at e
  split at e
  · split at e
    · obtain ⟨l,u,w,s⟩ := e
      have p := pruned_sound s
      rw [Nat.add_sub_of_le l] at p
      exact ⟨l,u,w,p⟩
    exact e
  exact e

theorem check_complete (p : pins j k a r v) (e : probe k j r (a h) (.later t ys)) :
    check j k r v h (a h) (.later t ys) := by
  rw [check]
  split
  · rename_i z
    split
    · rename_i ok
      obtain ⟨l,u,w,s⟩ := e
      refine ⟨l,u,w,?_⟩
      have eq : v.2 z.choose=h := z.choose_spec
      rw [←congrArg a eq]
      apply pruned_complete p ok.1 ok.2
      rw [Nat.add_sub_of_le l,eq]
      exact s
    exact e
  exact e

def gather (j : ℕ) (k : Fin 3) (r : Ticket) (v : Names n) (a : Bucket n) (u : Probe) :=
  ∃ h,check j k r v h (a h) u

theorem admitted : pins j k a r v ↔
    acceptsProbes j (gather j k r v a) ∧ ∀ h,assigned k j r v h (a h) := by
  constructor
  · intro p
    obtain ⟨⟨lt,miss,past,later,last,cover⟩,named⟩ := (admission k j r a v).mp p
    refine ⟨⟨lt,miss,past,?_,last,cover⟩,named⟩
    intro i l u zs hz
    obtain ⟨h,e⟩ := later i l u zs hz
    exact ⟨h,check_complete p e⟩
  rintro ⟨⟨lt,miss,past,later,last,cover⟩,named⟩
  apply (admission k j r a v).mpr
  refine ⟨⟨lt,miss,past,?_,last,cover⟩,named⟩
  intro i l u zs hz
  obtain ⟨h,e⟩ := later i l u zs hz
  exact ⟨h,check_sound e⟩

theorem pinCost_eq (j : ℕ) (k : Fin 3) (v : Names n) :
    pinCost j k v = avg fun a : Bucket n => Load.unitCap k * avg fun r : Ticket =>
      Masks.ind (acceptsProbes j (gather j k r v a) ∧ ∀ h,assigned k j r v h (a h)) := by
  unfold pinCost
  simp_rw [admitted]

#print axioms earlyRoot
#print axioms pruned_complete
#print axioms admitted
#print axioms pinCost_eq
end

open _root_.Alias29.Digest (Ticket)
open scoped Classical
section
variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]
    {M : I → Type} [∀ i,Fintype (M i)]

def localAvg (w : I → A → ℚ) (f : ∀ i,A→M i) (i:I) (b:M i) :=
  avg fun x => if f i x = b then w i x else 0

def sumReports (w : I → A → ℚ) (f : ∀ i,A→M i) (P : (∀ i,M i) → ℚ) :=
  ∑ b : ∀ i,M i,(∏ i,localAvg w f i (b i))*P b

/-- Unlike a common report space, each helper only reports its own remaining tests. -/
theorem separate (w : I → A → ℚ) (f : ∀ i,A → M i) (P : (∀ i,M i) → ℚ) :
    avg (fun a : I → A => (∏ i,w i (a i))*P (fun i => f i (a i))) =
    sumReports w f P := by
  unfold sumReports localAvg
  have row (b : ∀ i,M i) : (∏ i,avg fun x => if f i x=b i then w i x else 0) =
      (∑ a : I → A, ∏ i, if f i (a i)=b i then w i (a i) else 0) / (Fintype.card (I → A):ℚ) := by
    unfold avg
    rw [prod_div_distrib,prod_const,Finset.card_univ,Fintype.card_fun,Nat.cast_pow]
    rw [Fintype.prod_sum (fun i x => if f i x=b i then w i x else 0)]
  simp_rw [row,div_mul_eq_mul_div]
  rw [←sum_div,avg]
  simp_rw [sum_mul]
  rw [sum_comm (s:=univ (α:=∀ i,M i))]
  refine congrArg (fun z : ℚ => z / Fintype.card (I → A)) (sum_congr rfl fun a _ => ?_)
  rw [sum_eq_single (fun i => f i (a i))]
  · simp
  · intro b _ ne
    obtain ⟨i,hi⟩ : ∃ i,f i (a i)≠b i := by
      by_contra! h
      exact ne (funext h).symm
    rw [prod_eq_zero (mem_univ i) (by simp [hi]),zero_mul]
  · simp
end

variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket) (v : Names n)
abbrev Responses (h : Fin n) := ↥(Set.range (check j k r v h))
instance responseFinite (h : Fin n) : Fintype (Responses k j r v h) := Fintype.ofFinite _

def respond (h : Fin n) (x : Ticket) : Responses k j r v h :=
  ⟨check j k r v h x,⟨x,rfl⟩⟩

def mass (h : Fin n) (b : Responses k j r v h) :=
  localAvg (M:=Responses k j r v) (fun i x => Masks.ind (assigned k j r v i x)) (respond k j r v) h b

def pool (b : ∀ h, Responses k j r v h) (u : Probe) := ∃ h,(b h).val u

def amount :=
  sumReports (M:=Responses k j r v) (fun h x => Masks.ind (assigned k j r v h x)) (respond k j r v)
    (fun b => Masks.ind (acceptsProbes j (pool k j r v b)))

theorem amount_eq :
    avg (fun a : Bucket n => Masks.ind (pins j k a r v)) = amount k j r v := by
  unfold amount
  rw [← separate]
  apply congrArg avg
  funext a
  rw [admitted,←Masks.allProduct (fun h => assigned k j r v h (a h))]
  change _ = _ * Masks.ind (acceptsProbes j (gather j k r v a))
  simp only [Masks.ind]
  split_ifs <;> simp_all

theorem mass_nonneg (h : Fin n) (b : Responses k j r v h) :
    0 ≤ mass k j r v h b := by
  unfold mass localAvg avg
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro i _
  simp only [Masks.ind]
  split_ifs <;> norm_num

theorem pin_eq : pinCost j k v = Load.unitCap k * avg (fun r => amount k j r v) := by
  rw [positiveExpansion]
  simp_rw [←expandAt,amount_eq]

def row (l : Fin 44) : Rates := fun b i =>
  if h : 3 ≤ i.val+1 then
    if inRange l then
      ((i.val+1).descFactorial 3:ℚ) * ∑ s : Fin 3,
        Load.unitCap b * avg (fun t => amount b l.val t (s,firstThree h))
    else 0
  else 0

theorem ordered_row (l : Fin 44) : ordered l = row l := by
  funext b i
  simp only [ordered,row,pin_eq]

theorem total_eq : totalOrdered = ∑ l : Fin 44,tableCost (row l) := by
  simp only [totalOrdered,ordered_row]

#print axioms separate
#print axioms mass_nonneg
#print axioms pin_eq
#print axioms total_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
