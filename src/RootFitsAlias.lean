import RootFitsLayout
import RootOfferScan
namespace Short2755.Primary.RootGame.FitsCert
open Windows RateAudit Finset Distinct Grid.Join.CoverageSplit.RootInput Placement.Decode
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000

def mult (d a : ℕ) := if a < d then 5 else 6
def digit (d a : ℕ) (i : Fin (mult d a)) :=
  if a < d then 5*a+i.val else 5*d+6*(a-d)+i.val

theorem digitInfo (d a n : ℕ) (h : a < n) (hd : d ≤ n) (i : Fin (mult d a)) :
    digit d a i < 6*n-d ∧ Offer.weighted d (digit d a i) = a := by
  have hi := i.isLt
  unfold mult at hi
  unfold Offer.weighted digit
  split_ifs at * <;> omega

abbrev Tags (p : P) := Fin (mult 960 p.2.1) × Fin (mult 312 p.2.2.2)
abbrev Alias := Σ p : P, Tags p

def pos (p : P) : Offer.Pos := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩
theorem multiplicity (p : P) : Fintype.card (Tags p) = copies (cls p) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  unfold mult cls kind
  split_ifs <;> decide +kernel
theorem owners (p : P) : Offer.owners (pos p) = 16*2^(cls p).val := by
  unfold Offer.owners pos cls kind
  simp only
  split_ifs <;> decide +kernel
theorem number : Fintype.card Alias = Fintype.card Location := by
  rw [Fintype.card_sigma,Fintype.card_fin]
  simp_rw [multiplicity]
  exact massFull

abbrev Digits := Fin 512 × Fin 4992 × Fin 512 × Fin 2160
def limbs (i : Alias) : Digits :=
  (i.1.1,⟨digit 960 i.1.2.1 i.2.1,(digitInfo 960 _ 992 i.1.2.1.isLt (by decide) _).1⟩,
    i.1.2.2.1,⟨digit 312 i.1.2.2.2 i.2.2,(digitInfo 312 _ 412 i.1.2.2.2.isLt (by decide) _).1⟩)

def pack (x : Digits) : Location :=
  let h := x.1.val+512*x.2.2.1.val+262144*(x.2.1.val%128)+33554432*(x.2.2.2.val%16)
  let l := x.2.1.val/128+39*(x.2.2.2.val/16)
  ⟨h*5265+l,by change h*5265+l < 2826625351680; unfold h l; omega⟩
def indices (l : Location) : ℕ × ℕ × ℕ × ℕ :=
  let h := l.val / 5265
  let b := l.val % 5265
  (h % 512,h/262144%128 + 128*(b%39),h/512%512,h/33554432+16*(b/39))
theorem unpack (x : Digits) :
    indices (pack x) = (x.1.val,x.2.1.val,x.2.2.1.val,x.2.2.2.val) := by
  simp only [indices,pack,Prod.mk.injEq]
  let y := x.2.1.val%128 + 128*(x.2.2.2.val%16)
  let z := x.2.2.1.val + 512*y
  let w := x.1.val + 512*z
  let l := x.2.1.val/128+39*(x.2.2.2.val/16)
  have cut (n a b : ℕ) (ha : a < n) :
      (a+n*b)/n = b ∧ (a+n*b)%n = a := by
    rw [Nat.add_mul_div_left _ _ (by omega : 0 < n),Nat.div_eq_of_lt ha,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,zero_add]
    exact ⟨rfl,rfl⟩
  have e : (x.1.val+512*x.2.2.1.val+262144*(x.2.1.val%128)+33554432*(x.2.2.2.val%16))*5265+
      (x.2.1.val/128+39*(x.2.2.2.val/16)) = l + 5265*w := by unfold w z y l; ring
  obtain ⟨a,b⟩ := cut 5265 l w (by unfold l; omega)
  obtain ⟨c,d⟩ := cut 512 x.1.val z x.1.isLt
  obtain ⟨i,j⟩ := cut 512 x.2.2.1.val y x.2.2.1.isLt
  obtain ⟨u,v⟩ := cut 128 (x.2.1.val%128) (x.2.2.2.val%16) (by omega)
  obtain ⟨m,n⟩ := cut 39 (x.2.1.val/128) (x.2.2.2.val/16) (by omega)
  have e1 : w/262144 = y := by
    change w/512 = z at c
    rw [show 262144=512*512 from rfl,← Nat.div_div_eq_div_mul,c]
    exact i
  have e2 : w/33554432 = x.2.2.2.val%16 := by
    rw [show 33554432=262144*128 from rfl,←Nat.div_div_eq_div_mul,e1]
    exact u
  rw [e,a,b,e1,e2]
  change w/512 = z at c
  change w%512 = _ at d
  change z%512 = _ at j
  change y%128 = _ at v
  change l/39 = _ at m
  change l%39 = _ at n
  rw [c,d,j,v,m,n]
  omega
def decode (x : ℕ × ℕ × ℕ × ℕ) : Offer.Pos :=
  ⟨x.1,Offer.weighted 960 x.2.1,x.2.2.1,Offer.weighted 312 x.2.2.2⟩

theorem read (i : Alias) : Offer.position (pack (limbs i)) = pos i.1 := by
  change decode (indices (pack (limbs i))) = _
  rw [unpack]
  simp only [decode,limbs,pos,(digitInfo 960 _ 992 i.1.2.1.isLt (by decide) i.2.1).2,
    (digitInfo 312 _ 412 i.1.2.2.2.isLt (by decide) i.2.2).2]

theorem inject : Function.Injective (fun i : Alias => pack (limbs i)) := by
  intro i j e
  have a := congrArg Offer.position e
  rw [read,read] at a
  have p : i.1 = j.1 := by
    simp only [pos,Offer.Pos.mk.injEq] at a
    exact Prod.ext (Fin.ext a.1) (Prod.ext (Fin.ext a.2.1)
      (Prod.ext (Fin.ext a.2.2.1) (Fin.ext a.2.2.2)))
  obtain ⟨i,a⟩ := i
  obtain ⟨j,b⟩ := j
  change i = j at p
  subst j
  have s := congrArg indices e
  simp only [unpack,Prod.mk.injEq,limbs] at s
  have d (n x : ℕ) (u v : Fin (mult n x)) (h : digit n x u = digit n x v) : u = v := by
    apply Fin.ext
    unfold digit at h
    split at h <;> omega
  exact congrArg (Sigma.mk i) (Prod.ext (d _ _ _ _ s.2.1) (d _ _ _ _ s.2.2.2))

def aliasEquiv : Alias ≃ Location :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inject,number⟩)
#print axioms aliasEquiv
#print axioms read
end
end Short2755.Primary.RootGame.FitsCert
