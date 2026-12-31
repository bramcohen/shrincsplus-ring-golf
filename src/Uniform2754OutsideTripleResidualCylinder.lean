import Uniform2754OutsideTripleResidualScreen
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Last
open Finset Contacts PhysicalRanks Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Alias29.Header.Price (endpoint)
open scoped Classical
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 12000

/-- One residue modulo 4098 fixes both the site and incoming bit. -/
def base (x : ℕ) (y : Site) (b : Bool) : ℕ :=
  let r := (y.val + 2049 - (2^27*x)%2049)%2049
  r + (if r%2=b.toNat then 0 else 2049)

def fresh (x : ℕ) (y : Site) (b : Bool) (d : Fin 32752) : Event.Fresh :=
  ⟨base x y b + 4098*d.val,by
    change _ < 134217728
    unfold base
    dsimp only
    split <;> omega⟩

theorem endpoint_fresh (x : ℕ) (y : Site) (b : Bool) (d : Fin 32752) :
    _root_.Alias29.Header.Price.endpoint x (fresh x y b d) = y := by
  apply Fin.ext
  unfold _root_.Alias29.Header.Price.endpoint fresh base
  dsimp only
  have h : (2^27*x)%2049 ≤ y.val + 2049 :=
    le_trans (Nat.mod_lt _ (by decide : 0 < 2049)).le (Nat.le_add_left _ _)
  rw [show 4098*d.val = 2049*(2*d.val) by ring, ←Nat.add_assoc,
    Nat.add_mul_mod_self_left,←Nat.add_assoc]
  split <;> simp only [Nat.add_zero,Nat.add_mod_right]
  all_goals
    rw [Nat.add_mod_mod,←Nat.mod_add_mod (2^27*x) 2049, Nat.add_sub_of_le h,
      Nat.add_mod_right,Nat.mod_eq_of_lt y.isLt]

private theorem parity (r d : ℕ) (b : Bool) :
    (r + (if r%2=b.toNat then 0 else 2049) + 4098*d)%2 = b.toNat := by
  cases b
  · change (r + (if r%2=0 then 0 else 2049) + 4098*d)%2 = 0
    split <;> omega
  · change (r + (if r%2=1 then 0 else 2049) + 4098*d)%2 = 1
    split <;> omega

theorem bit_fresh (x : ℕ) (y : Site) (b : Bool) (d : Fin 32752) :
    (fresh x y b d).val%2 = b.toNat := by
  unfold fresh base
  exact parity _ _ b

structure Spec where
  site : Site
  before : Bool
  u : Bool
  v : Bool

def column (s : Spec) : Column := (s.u,s.v,rankEquiv.symm 0)
def Matches (s : Spec) (x : Ticket) : Prop :=
  (Event.path 0 x).site 44 = s.site ∧ Event.turn x 43 = s.before ∧
    Event.turn x 44 = s.u ∧ Event.turn x 45 = s.v ∧
    Event.terminal 0 x = realize s.site (column s)

abbrev Choices := Event.Prefix 0 × Fin 32752 × Paths.Vector11 × Event.Other 0

def build (s : Spec) (a : Choices) : Ticket :=
  (Event.pack 0).symm (a.1,(fresh a.1.val s.site s.before a.2.1,column s),a.2.2)

theorem build_inj (s : Spec) : Function.Injective (build s) := by
  rintro ⟨x,d,w⟩ ⟨x',d',w'⟩ e
  have h := (Event.pack 0).symm.injective e
  change (x,(fresh x.val s.site s.before d,column s),w) =
    (x',(fresh x'.val s.site s.before d',column s),w') at h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl,⟨hd,_⟩,rfl⟩
  have u := congrArg Fin.val hd
  change base x.val s.site s.before + 4098*d.val =
    base x.val s.site s.before + 4098*d'.val at u
  rw [show d=d' by apply Fin.ext; omega]

theorem build_ok (s : Spec) (a : Choices) : Matches s (build s a) := by
  have term := Event.pack_end 0 (build s a)
  have bits := Event.next_bit 0 (build s a) 26 (by decide)
  have hp : Event.pack 0 (build s a) =
      (a.1,(fresh a.1.val s.site s.before a.2.1,column s),a.2.2) :=
    Equiv.apply_symm_apply _ _
  rw [hp] at term bits
  dsimp only at term bits
  rw [endpoint_fresh] at term
  refine ⟨congrArg End.x term,?_,congrArg End.u term,congrArg End.v term,term⟩
  change (Event.turn (build s a) 43).toNat = (fresh a.1.val s.site s.before a.2.1).val/1%2 at bits
  rw [Nat.div_one,bit_fresh] at bits
  revert bits
  cases Event.turn (build s a) 43 <;> cases s.before <;> decide

#print axioms build_ok

set_option maxHeartbeats 700000


theorem ratio : (Fintype.card Choices : ℚ) / Fintype.card Ticket = 32752/(2^27*1020) := by
  have h : (0:ℚ) < Fintype.card Ticket := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_eq_div_iff h.ne' (by norm_num),Fintype.card_congr (Event.pack 0)]
  simp only [Choices,Event.Packed,Fintype.card_prod,Fintype.card_bool,cardRank,Event.Fresh,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem meanFloor {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y) (inj : Function.Injective f)
    (p : Y → Prop) (covers : ∀ x, p (f x)) :
    (Fintype.card X : ℚ)/Fintype.card Y ≤ avg (fun y => Masks.ind (p y)) := by
  have h : (univ : Finset X).card ≤ (univ.filter p).card :=
    card_le_card_of_injOn f (fun x _ => mem_filter.mpr ⟨mem_univ _, covers x⟩) inj.injOn
  rw [card_univ] at h
  unfold avg Masks.ind
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast h

theorem costFloor (A : Occurrence) (s : Spec) (t : Fin 4 → Spec)
    (h : ∀ (a : Bucket 4) (r : Ticket), (∀ i, Matches (t i) (a i)) → Matches s r → A 0 4 a r) :
    Load.unitCap 0 * (32752/(2^27*1020))^5 ≤ occurrenceCost A 0 4 := by
  let f : ((Fin 4 → Choices) × Choices) → Bucket 4 × Ticket :=
    fun z => (fun i => build (t i) (z.1 i),build s z.2)
  have inj : Function.Injective f := by
    intro x y e
    exact Prod.ext (funext fun i => build_inj (t i) (congrFun (congrArg Prod.fst e) i))
      (build_inj s (congrArg Prod.snd e))
  have b := meanFloor f inj (fun z => A 0 4 z.1 z.2)
    (fun _ => h _ _ (fun _ => build_ok ..) (build_ok ..))
  rw [avgProd] at b
  rw [occurrenceCost,avgTimes,←ratio]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos 0)
  refine le_trans (le_of_eq ?_) b
  simp only [Bucket,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  rw [div_pow,show 5=4+1 by rfl,pow_succ _ 4,pow_succ _ 4]

#print axioms costFloor

def target : Spec := ⟨1,true,false,false⟩
def helper (i : Fin 4) : Spec :=
  match i.val with
  | 0 => ⟨1,false,false,false⟩
  | 1 => ⟨1024,false,false,false⟩
  | 2 => ⟨512,false,true,false⟩
  | _ => ⟨513,false,false,true⟩

/-- Keep both local failures, including ranks, and every requirement on and
after digit 43. Earlier requirements of regular and First are omitted. -/
def lastOnly : Occurrence := fun k _ a r =>
  Event.valid k a r 43 ∧ Guard (Event.terminal k ∘ a) (Event.terminal k r) ∧
    ¬Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) 43 ∧
    ¬Immediate (Event.tapes k a) (Event.path k r) 43

theorem covers (k : Fin 3) (n : ℕ) :
    occurrenceCost (deepAt 43) k n ≤ occurrenceCost lastOnly k n := by
  apply avgMono
  intro a
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro r
  unfold Masks.ind
  split
  · rename_i h
    rw [if_pos (show lastOnly k n a r from ⟨h.1.1 43 (by decide),h.1.2,h.2.2.1,h.2.2.2.1⟩)]
  exact ite_nonneg zero_le_one le_rfl

theorem witness (p : Tapes (Fin 4)) (w : Path) (u : Fin 4 → ℕ → ℕ) (v : ℕ → ℕ)
    (t : w.site 44 = 1) (b : w.dir 43 = true)
    (s : ∀ i, p.pos i 44 = (helper i).site)
    (d : ∀ i, p.dir i 43 = false)
    (e : ∀ i, p.dir i 44 = (helper i).u)
    (f : ∀ i, p.dir i 45 = (helper i).v) :
    Valid p w u v 43 ∧ ¬Direct p w u v 43 ∧ ¬Immediate p w 43 := by
  have twin (x : Site) : (step x true).val = ((step x false).val + 1)%2049 := by
    change (2*x.val+1)%2049 = ((2*x.val+0)%2049 + 1)%2049
    rw [Nat.add_zero,Nat.mod_add_mod]
  have sibling : Sibling w 43 = 0 := by
    have h := (w.follows 43).symm.trans t
    rw [b] at h
    rw [Sibling,b]
    apply Fin.ext
    have a := twin (w.site 43)
    rw [h] at a
    have q := (step (w.site 43) false).isLt
    change 1 = ((step (w.site 43) false).val + 1)%2049 at a
    change (step (w.site 43) false).val = 0
    omega
  constructor
  · left
    rw [sibling]
    change Joined p 2 44 0
    rw [Contacts.Joined]
    intro c
    cases c
    · right
      refine ⟨1,?_⟩
      rw [s,e]
      rfl
    left
    rw [Contacts.Joined]
    intro g
    cases g
    · right
      refine ⟨2,?_⟩
      rw [p.follows 2 44,s,e,f]
      rfl
    · right
      refine ⟨3,?_⟩
      rw [p.follows 3 44,s,e,f]
      rfl
  constructor
  · rintro (⟨i,h⟩|⟨i,h,_⟩)
    · rw [sibling] at h
      have a := (s i).symm.trans h
      exact (show ∀ i, (helper i).site ≠ 0 by decide) i a
    rw [sibling,d] at h
    have q := (p.follows i 43).symm.trans (s i)
    rw [d] at q
    have a := twin (p.pos i 43)
    change step (p.pos i 43) true = 0 at h
    rw [h,q] at a
    exact (show ∀ i, 0 ≠ ((helper i).site.val + 1)%2049 by decide) i a
  intro h
  obtain ⟨i,r⟩ := h true
  rw [sibling] at r
  change Pair (p.pos i 44) 1 at r
  rw [s] at r
  exact (show ∀ i, ¬Pair (helper i).site 1 by unfold Pair; decide) i r

theorem realized (a : Bucket 4) (r : Ticket) (ha : ∀ i, Matches (helper i) (a i))
    (hr : Matches target r) : lastOnly 0 4 a r := by
  obtain ⟨valid,nd,ni⟩ := witness (Event.tapes 0 a) (Event.path 0 r) (Event.digits ∘ a)
    (Event.digits r) hr.1 hr.2.1 (fun i => (ha i).1)
    (fun i => (ha i).2.1.trans (by fin_cases i <;> rfl))
    (fun i => (ha i).2.2.1) (fun i => (ha i).2.2.2.1)
  refine ⟨valid,?_,nd,ni⟩
  have ge : Event.terminal 0 r = Event.terminal 0 (a 0) :=
    hr.2.2.2.2.trans (ha 0).2.2.2.2.symm
  rw [ge]
  exact ⟨⟨0,Or.inr ⟨rfl,le_rfl⟩⟩,⟨0,Or.inl ⟨rfl,le_rfl⟩⟩,Or.inl ⟨0,Or.inr ⟨rfl,le_rfl⟩⟩⟩

theorem lastTooLarge :
    16720 / 10^6 ≤ Load.commonPrice 0 3 * occurrenceCost lastOnly 0 4 := by
  have p : 0 ≤ Load.commonPrice 0 3 := by unfold Load.commonPrice Load.common; positivity
  exact le_trans (by decide +kernel) (mul_le_mul_of_nonneg_left (costFloor lastOnly target helper realized) p)

#print axioms lastTooLarge
#print axioms covers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Last

-- rss41003
