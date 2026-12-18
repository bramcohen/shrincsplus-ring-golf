import Uniform2754HighSourceOrbitFirstRoleFirstPick
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2600
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
def earliest (k : Fin 3) (B : ℕ) (U : Finset (Fin n)) (v : DrawRanks n) (e : Shape n) :=
  ∃ (x : Ticket) (b : Bucket n), essential B k x b U ∧
    sameLate (B/4) x.2 v.1 ∧ e.1=readBits x B (46-B) ∧
    (∀ i∈U,sameLate (B/4) (b i).2 (v.2 i) ∧ firstContact k B x (b i) (e.2 i)) ∧
    ∀ i∉U,e.2 i=⟨0,0,[]⟩
namespace Plan
variable {j B : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)
theorem firstAdmitted (a : ↥s ↪ Fin n) (U : Finset (Fin n))
    (c : Chart n k (j+1) (j+12) B) (m : c∈Chart.same (d.ledger s B) a U)
    (z : Population n) (e : c.compatible d.frame d.w.width z) :
    common d.target (d.helpers a) z := by
  obtain ⟨u,eq,_⟩ := mem_filter.mp m
  obtain ⟨x,b,_,⟨_,l,sub,S,v,i,w,rfl⟩,_⟩ := d.listed _ u
  refine ⟨e.1.1,?_⟩
  unfold helpers
  rw [←eq]
  exact fun i => ⟨(e.2 i).1.1,(e.2 i).2⟩

def firstBill (B : ℕ) (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) :=
  ∑ c∈Chart.same (d.ledger s B) a U,c.rate d.frame d.w.width z

theorem firstRankBill {C : ℕ → ℚ} (h : loose (B/4) d.Q) (g : ∀ i,loose (B/4) (d.A i))
    (rate : ∀ (a : ↥s ↪ Fin n) (U : Finset (Fin n)) z,common d.target (d.helpers a) z →
      avg (fun v => d.firstBill B a U (rerankAll (B/4) z v)) ≤ C U.card * U.card.factorial) :
    Chart.enough (d.ledger s B) s d.frame d.w.width d.baseMass C := by
  intro a U
  rw [Chart.rateSum _ _ _ _ (d.firstAdmitted a U),baseMass,mul_assoc _ (C U.card)]
  exact refreshed (freeTarget k r j h) (freeHeld _ (freeMarked xs k r j g)) _ (rate a U)
#print axioms firstRankBill
def firstSelected (B : ℕ) (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) :=
  (Chart.same (d.ledger s B) a U).filter fun c => c.compatible d.frame d.w.width z

theorem firstFixed (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n)
    (c : Chart n k (j+1) (j+12) B) (m : c∈d.firstSelected B a U z) :
    c.H=(fun x => d.target x ∧ x.2=z.1.2) ∧
    c.A=(fun i x => markedHistory d.A xs k r j i x ∧ (i∈U → x.2=(z.2 i).2)) ∧
    c.D=schedule a ∧ c.S=U := by
  obtain ⟨p,e⟩ := mem_filter.mp m
  obtain ⟨u,eq,su⟩ := mem_filter.mp p
  refine ⟨?_,?_,eq,su⟩
  · obtain ⟨x,b,_,⟨_,l,sub,S,v,i,w,rfl⟩,_⟩ := d.listed _ u
    have ee : z.1.2=x.2 := e.1.2
    rw [ee]
    rfl
  obtain ⟨x,b,_,⟨_,l,sub,S,v,i,w,rfl⟩,_⟩ := d.listed _ u
  change S=U at su
  subst S
  funext t q
  apply propext
  refine and_congr Iff.rfl ?_
  have ee : t∈U → (z.2 t).2=(b t).2 := (e.2 t).1.2
  exact ⟨fun a h => (a h).trans (ee h).symm,fun a h => (a h).trans (ee h)⟩

theorem firstUnique (B : ℕ) (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) :
    Set.InjOn (fun c : Chart n k (j+1) (j+12) B => c.shape) (d.firstSelected B a U z : Set (Chart n k (j+1) (j+12) B)) := by
  intro c u e v hv
  obtain ⟨ch,ca,cd,cs⟩ := d.firstFixed a U z c u
  obtain ⟨eh,ea,ed,es⟩ := d.firstFixed a U z e v
  exact Chart.extShape (ch.trans eh.symm) (ca.trans ea.symm) (cd.trans ed.symm)
    (cs.trans es.symm) hv

def firstEmitting (B : ℕ) (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) :=
  (d.firstSelected B a U z).image Chart.shape

theorem firstShaped (B : ℕ) (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) :
    d.firstBill B a U z = ∑ e∈d.firstEmitting B a U z,cost U e := by
  rw [firstEmitting,sum_image (d.firstUnique B a U z),firstSelected,sum_filter,firstBill]
  refine sum_congr rfl fun c m => ?_
  have hs : c.S=U := (mem_filter.mp m).2.2
  simp only [Chart.rate,Chart.weight,hs,Masks.ind,ite_mul,zero_mul,one_mul,cost,Chart.shape]
#print axioms firstShaped
theorem firstOccurs (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) (v : DrawRanks n)
    {e : Shape n} (m : e∈d.firstEmitting B a U (rerankAll (B/4) z v)) :
    earliest k B U v e := by
  obtain ⟨c,h,rfl⟩ := mem_image.mp m
  obtain ⟨p,q⟩ := mem_filter.mp h
  obtain ⟨u,_,su⟩ := mem_filter.mp p
  obtain ⟨x,b,_,⟨_,l,sub,S,w,i,t,rfl⟩,first⟩ := d.listed _ u
  change S=U at su
  subst S
  refine ⟨x,b,t.2.1,?_,rfl,?_,?_⟩
  · have eq : refresh (B/4) z.1.2 v.1=x.2 := q.1.2
    rw [←eq]
    exact sameRefresh _ _ _
  · intro j h
    have eq : refresh (B/4) (z.2 j).2 (v.2 j)=(b j).2 := (q.2 j).1.2 h
    refine ⟨?_,?_⟩
    · rw [←eq]
      exact sameRefresh _ _ _
    exact first j h
  intro j h
  simp only [Chart.shape,make,if_neg h]

def firstCeiling (n : ℕ) (k : Fin 3) (B : ℕ) (C : ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ W : DrawRanks n → Finset (Shape n),
  (∀ v,∀ e∈W v,earliest k B U v e) →
  avg (fun v => ∑ e∈W v,cost U e) ≤ C U.card * U.card.factorial

theorem physicalPrice (lo : 29 ≤ n) (hi : n ≤ 73) (sub : s⊆slotsHere d.w.width d.w.depth)
    {C : ℕ → ℚ} (h : loose (B/4) d.Q) (g : ∀ i,loose (B/4) (d.A i))
    (rate : firstCeiling n k B C) (z : Scale) (zero : ∀ r,z.V r 0=0)
    {m : ℕ} {p : ℚ} (pos : 0 ≤ p) (route : Route n (j+1) m p)
    (start : j+1 ≤ m) (stop : m ≤ B) (cut : j+12 ≤ B) (last : B≤44) :
    avg (fun x => probability (d.permit s x)) ≤
      (∑ a : ↥s ↪ Fin n,d.baseMass a) * totalCensus n (j+12) B m p z s C := by
  refine (Chart.total (f:=d.frame) (g:=d.w.width) z lo hi route start stop cut last (d.ledger s B) (d.permit s) ?_).trans ?_
  · intro x b v
    obtain ⟨c,e,a⟩ := (BatchPlan.compact (d.applied s B) (d.ordered s B) (d.firstPrint s B)).choose_spec.1
      x b ⟨last,sub,v⟩
    exact ⟨c,e,a.1.1 _ stop⟩
  refine Chart.complete _ z zero m pos ?_ ?_
  · apply d.firstRankBill h g
    intro a U w _
    simp_rw [firstShaped]
    exact rate U _ (fun v _ => d.firstOccurs a U w v)
  intro c m
  obtain ⟨x,b,_,⟨_,l,sub,S,v,a,t,rfl⟩,_⟩ := d.listed _ m
  exact ⟨a,rfl⟩
#print axioms physicalPrice
end Plan
end AnyCut
end Suffix
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {B i : ℕ}
def shift (k : Fin 3) (B : ℕ) (r x : Ticket) (i : ℕ) : ℤ :=
  (((Event.path k x).site (B+i)).val : ℤ) - size i * ((Event.path k r).site B).val

def residue (k : Fin 3) (B : ℕ) (r x : Ticket) (i : ℕ) : ℤ :=
  shift k B r x i % 2049

theorem forward (k : Fin 3) (B : ℕ) (r x : Ticket) (i : ℕ) :
    residue k B r x (i+1) =
      (2 * residue k B r x i + ((Event.path k x).dir (B+i)).toNat) % 2049 := by
  unfold residue shift
  rw [←Nat.add_assoc,(Event.path k x).follows,size_succ,mul_assoc]
  simp only [step]
  omega

theorem front (k : Fin 3) (B : ℕ) (r x : Ticket) (i : ℕ) (h : i<10)
    (p : residue k B r x (i+1)<size (i+1)) :
    residue k B r x i < size i ∨
       (1024≤residue k B r x i ∧ residue k B r x i ≤1024+size i) := by
  have q := bitNat ((Event.path k x).dir (B+i))
  unfold bit at q
  rw [forward,size_succ] at p
  have s : size i ≤ 512 := (size_mono (show i≤9 by omega)).trans (by decide)
  unfold residue at *
  omega

theorem realized (k : Fin 3) (B : ℕ) (r x : Ticket) (i : ℕ) (l : B+i≤45)
    (p : (i=0 ∧ residue k B r x i=0) ∨
       (1024≤residue k B r x i ∧ residue k B r x i ≤1024+size i)) :
    ∃ v,contact k B r x v ∧ v.lag=i := by
  obtain ⟨len,ok⟩ := readBitsOk x (B+i) (46-(B+i))
  refine ⟨⟨i,residue k B r x i,readBits x (B+i) (46-(B+i))⟩,
    ⟨⟨l,by dsimp only;omega,p⟩,?_,ok⟩,rfl⟩
  simp only [FrameOf.atSite,Geometry.same,Geometry.orient,
    Bool.false_eq_true,if_false,residue,shift,Int.emod_emod]

theorem landed (k : Fin 3) (B : ℕ) (r x : Ticket) (i : ℕ) (l : B+i ≤ 45) (e : i ≤ 10)
    (p : residue k B r x i<size i) :
    ∃ v,contact k B r x v ∧ v.lag ≤ i := by
  induction i with
  | zero =>
    have h : residue k B r x 0=0 := by
      rw [show size 0=1 by decide] at p
      unfold residue at *
      omega
    obtain ⟨v,a,b⟩ := realized k B r x 0 l (Or.inl ⟨rfl,h⟩)
    exact ⟨v,a,b.le⟩
  | succ i ih =>
    rcases front k B r x i (by omega) p with q|q
    · obtain ⟨v,a,b⟩ := ih (by omega) (by omega) q
      exact ⟨v,a,b.trans (Nat.le_succ _)⟩
    obtain ⟨v,a,b⟩ := realized k B r x i (by omega) (Or.inr q)
    exact ⟨v,a,b.le.trans (Nat.le_succ _)⟩

theorem lagBound {v : Role} (h : firstContact k B r x v) : v.lag ≤ 10 := by
  by_cases e : B+10 ≤ 45
  · by_cases p : residue k B r x 10 < size 10
    · obtain ⟨w,a,b⟩ := landed k B r x 10 e le_rfl p
      exact (h.2.1 w a).trans b
    have q : 1024≤residue k B r x 10 ∧ residue k B r x 10 ≤1024+size 10 := by
      rw [show size 10=1024 by decide] at p ⊢
      unfold residue at *
      omega
    obtain ⟨w,a,b⟩ := realized k B r x 10 e (Or.inr q)
    exact (h.2.1 w a).trans b.le
  have a := h.1.1.1
  omega
#print axioms lagBound
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
