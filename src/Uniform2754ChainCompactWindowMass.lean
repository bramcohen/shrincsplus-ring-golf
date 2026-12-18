import Uniform2754OutsideTripleRepairGreedy
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length
open Finset Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option Elab.async false
set_option maxRecDepth 22000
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
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length
