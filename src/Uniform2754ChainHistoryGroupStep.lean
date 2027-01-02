import Uniform2754ChainHistoryGroupRates
import Uniform2754ChainHistoryGroup
import Uniform2754ChainBinsValid
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
open Finset Contacts Paired.ChainHistory Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
section
theorem triangle (n w : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ a ∈ range (n+1), ∑ q ∈ range (w+1), f a q) =
      ∑ t ∈ range (n+w+1), ∑ q ∈ range (w+1),
        if q ≤ t ∧ t-q ≤ n then f (t-q) q else 0 := by
  let R := (range (n+1)) ×ˢ (range (w+1))
  let S := ((range (n+w+1)) ×ˢ (range (w+1))).filter (fun x => x.2 ≤ x.1 ∧ x.1-x.2 ≤ n)
  have a : (∑ x ∈ R, f x.1 x.2) = ∑ y ∈ S, f (y.1-y.2) y.2 := by
    refine sum_bij' (fun x _ => (x.1+x.2,x.2)) (fun y _ => (y.1-y.2,y.2)) ?_ ?_ ?_ ?_ ?_
    all_goals rintro ⟨j,k⟩ h; simp [R,S] at h ⊢ <;> omega
  simpa only [R,S,sum_filter,sum_product] using a

def diagonal (n w h : ℕ) (f : ℕ → ℕ → ℕ → ℚ) :=
  ∑ t ∈ range (n+w+1), ∑ l ∈ range (h+1), (h.choose l:ℚ) *
    ∑ q ∈ range (w+1), if q ≤ t ∧ t-q ≤ n then
      (n.choose (t-q):ℚ) * (w.choose q:ℚ) * f (t-q) q l else 0

theorem diagonalEq (n w h : ℕ) (f : ℕ → ℕ → ℕ → ℚ) :
    grouped n w h f = diagonal n w h f := by
  unfold grouped diagonal
  simp_rw [mul_sum]
  rw [triangle]
  apply sum_congr rfl
  intro t _
  rw [sum_comm (s:=range (h+1))]
  apply sum_congr rfl
  intro q _
  split
  · apply sum_congr rfl; intros; ring
  · simp

#print axioms diagonalEq
end

section
variable {H : Type} [Fintype H] [DecidableEq H]

def selected (A W L : Finset H) : Kind → Finset H
  | .free => A
  | .older => W
  | .fresh => L
  | _ => ∅

def tag (s : H → Kind) (B : Kind → Finset H) (j : H) :=
  (s j, decide (j ∈ B (s j)))

theorem colored {s : H → Kind} {B : Kind → Finset H} (sub : ∀ c, B c ⊆ pool s c)
    (c : Kind) (d : Bool) :
    (univ.filter fun j => tag s B j = (c,d)) = if d then B c else pool s c \ B c := by
  ext j
  have iff : j ∈ B c → s j = c := fun h => (mem_filter.mp (sub c h)).2
  by_cases z : s j = c
  · cases d <;> simp [tag,z,pool]
  have h : j ∉ B c := fun h => z (iff h)
  cases d <;> simp [tag,z,pool,h]

theorem transport {s v : H → Kind} {B D : Kind → Finset H}
    (hs : ∀ c, B c ⊆ pool s c) (hv : ∀ c, D c ⊆ pool v c)
    (sizes : ∀ c, (pool s c).card = (pool v c).card)
    (sel : ∀ c, (B c).card = (D c).card) :
    ∃ e : Equiv.Perm H, s ∘ e = v ∧ ∀ c j, e j ∈ B c ↔ j ∈ D c := by
  have eq (y : Kind × Bool) :
      Fintype.card {j // tag v D j = y} = Fintype.card {j // tag s B j = y} := by
    obtain ⟨c,d⟩ := y
    rw [Fintype.card_subtype,Fintype.card_subtype,colored hv,colored hs]
    cases d <;> simp [card_sdiff_of_subset (hv c),card_sdiff_of_subset (hs c),sizes,sel]
  let E := fun y => Fintype.equivOfCardEq (eq y)
  let e := (Equiv.sigmaFiberEquiv (tag v D)).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv (tag s B)))
  have tg (j : H) : tag s B (e j) = tag v D j := (E _ ⟨j,rfl⟩).property
  have st (j) : s (e j) = v j := congrArg Prod.fst (tg j)
  refine ⟨e,funext st,?_⟩
  intro c j
  by_cases z : v j = c
  · have a := congrArg Prod.snd (tg j)
    simpa [tag,st,z] using a
  exact iff_of_false (fun h => z ((st j).symm.trans (mem_filter.mp (hs c h)).2))
    (fun h => z (mem_filter.mp (hv c h)).2)

theorem selectedSub {s : H → Kind} {A W L : Finset H} (a : A ⊆ pool s .free)
    (w : W ⊆ pool s .older) (l : L ⊆ pool s .fresh) :
    ∀ c, selected A W L c ⊆ pool s c := by
  intro c; cases c <;> simp [selected,a,w,l]
end

section
variable {H : Type} [Fintype H] [DecidableEq H]

def Symm (G : Table H) := ∀ (e : Equiv.Perm H) s, G (s ∘ e) = G s

theorem rowPerm (b i : ℕ) (e : Equiv.Perm H) (r : H → Run) (z : H → Fin (radix b)) (V : ℕ → ℚ) :
    row b (r ∘ e) (z ∘ e) i V = row b r z i V := by
  have ar : arrivals (r ∘ e) = arrivals r := by
    simp only [arrivals,card_filter]
    exact Equiv.sum_comp e (fun j => if (r j).toll=1 then 1 else (0:ℕ))
  have oc (j) : occupied (r ∘ e) j ↔ occupied r j := (e.surjective.exists (p:=fun x => ((r x).atSlot j).central = true)).symm
  have re : retained (r ∘ e) ↔ retained r := by
    simp only [retained,oc,Function.comp_apply]
    rw [←e.surjective.exists (p:=fun x => ((r x).atSlot 3).live = true)]
  have ou : Frame.outcome b (r ∘ e) (z ∘ e) = Frame.outcome b r z := by
    unfold Frame.outcome
    apply congrArg
    ext j
    simp only [_root_.Alias29.Transform.Dep.maximum,Function.comp_apply]
    refine le_antisymm (Finset.sup_le fun a _ => le_sup (f:=fun x => offerAt b ((r x).atom 2) (z x) j) (mem_univ (e a))) ?_
    apply Finset.sup_le
    intro a _
    obtain ⟨x,rfl⟩ := e.surjective a
    exact le_sup (f:=fun y => offerAt b ((r (e y)).atom 2) (z (e y)) j) (mem_univ x)
  simp only [row,ar,re,ou]

theorem weightPerm (b i : ℕ) (s : H → Kind) (G : Table H) (hs : Symm G)
    (r : H → Paired.Choice) (e : Equiv.Perm H) :
    weight b i (s ∘ e) G (r ∘ e) = weight b i s G r := by
  unfold weight
  congr 1
  let E := Equiv.arrowCongr e.symm (Equiv.refl (Fin (radix b)))
  refine Eq.trans (E.sum_comp _).symm ?_
  apply sum_congr rfl
  intro z _
  have sc := hs e (fun j => stepKind (s j) (r j))
  simp only [Function.comp_def] at sc ⊢
  rw [sc]
  exact rowPerm b i e (fun j => (r j).run) z _

end

section
variable {H : Type} [Fintype H] [DecidableEq H]

def permKeys (u b : ℕ) (s : H → Kind) (e : Equiv.Perm H) :
    Keys u b s ≃ Keys u b (s ∘ e) where
  toFun k j := k (e j)
  invFun k j := Fin.cast (by simp) (k (e.symm j))
  left_inv k := by funext j; apply Fin.ext; exact congrArg (fun x => (k x).val) (e.apply_symm_apply j)
  right_inv k := by funext j; apply Fin.ext; exact congrArg (fun x => (k x).val) (e.symm_apply_apply j)

theorem activePerm {s : H → Kind} {e : Equiv.Perm H} {A B : Finset H}
    (c : Kind) (r : H → Paired.Choice) (sub : ∀ j, e j ∈ A ↔ j ∈ B) :
    active s c r = A ↔ active (s ∘ e) c (r ∘ e) = B := by
  rw [Finset.ext_iff,Finset.ext_iff,e.surjective.forall (p:=fun x => x ∈ active s c r ↔ x ∈ A)]
  simp only [active,pool,mem_filter,mem_univ,Function.comp_apply,sub]

theorem exchange {s v : H → Kind} {A W L A' W' L' : Finset H}
    (a : A ⊆ pool s .free) (w : W ⊆ pool s .older) (l : L ⊆ pool s .fresh)
    (a' : A' ⊆ pool v .free) (w' : W' ⊆ pool v .older) (l' : L' ⊆ pool v .fresh)
    (sizes : ∀ c, (pool s c).card = (pool v c).card)
    (ea : A.card = A'.card) (ew : W.card = W'.card) (el : L.card = L'.card)
    (u b : ℕ) (G : Table H) (symm : Symm G) (i : ℕ) (t : Fin 4) :
    subtotal u b s (fun _ => t) G i A W L =
      subtotal u b v (fun _ => t) G i A' W' L' := by
  obtain ⟨e,rfl,m⟩ := transport (selectedSub a w l) (selectedSub a' w' l') sizes
    (by intro c; cases c <;> simp [selected,ea,ew,el])
  unfold subtotal
  apply sum_equiv (permKeys u b s e)
  · intro k
    have eq : route (permKeys u b s e k) = route k ∘ e := rfl
    simp only [sector,mem_filter,mem_univ,true_and,eq]
    exact and_congr (activePerm .free (route k) (m .free))
      (and_congr (activePerm .older (route k) (m .older))
        (activePerm .fresh (route k) (m .fresh)))
  intro k _
  have eq : route (permKeys u b s e k) = route k ∘ e := rfl
  rw [eq,weightPerm b i s G symm,ea,ew,el]
  exact congrArg (fun x => x * weight b i s G (route k)) (Equiv.prod_comp e
    (fun j => localCost (spikeW A'.card W'.card L'.card) (spikeH L'.card) t (s j) (route k j))).symm

theorem oneProfile (u b : ℕ) (s : H → Kind) (t : H → Fin 4) (G : Table H)
    (i : ℕ) (A W L : Finset H) :
    ∃ d : Fin 4, subtotal u b s t G i A W L = subtotal u b s (fun _ => d) G i A W L := by
  have choose : ∃ d : Fin 4, L.card = 1 → ∀ j ∈ L, t j = d := by
    by_cases h : L.card=1
    · obtain ⟨j,rfl⟩ := card_eq_one.mp h
      exact ⟨t j,by simp⟩
    exact ⟨0,fun z => (h z).elim⟩
  obtain ⟨d,hd⟩ := choose
  refine ⟨d,sum_congr rfl ?_⟩
  intro k hk
  apply congrArg (fun x => x * weight b i s G (route k))
  apply prod_congr rfl
  intro j _
  by_cases f : s j=.fresh
  · by_cases n : (route k j).shape=.dark
    · simp [localCost,n]
    by_cases h : L.card=1
    · have m : j ∈ L := by rw [←(mem_filter.mp hk).2.2.2];simp [active,pool,f,n]
      rw [hd h j m]
    simp [f,localCost,normalizedRate,spikeH,h]
  cases e : s j <;> simp [localCost,normalizedRate]
  contradiction

#print axioms exchange
#print axioms oneProfile
end

variable {H : Type} [Fintype H] [DecidableEq H]

-- The two ordinary counts a and q contribute a single t=a+q. The one
-- exceptional W profile uses its own row. H is l throughout.
abbrev Rows := ℕ → ℕ → Bool → ℚ
def estimate (u b : ℕ) (R : Rows) (a q l : ℕ) :=
  scalar u b a q l * R (a+q) l (spikeW a q l)

def Cover (u b : ℕ) (s : H → Kind) (G : Table H) (i : ℕ) (R : Rows) :=
  ∀ a ≤ (pool s .free).card, ∀ q ≤ (pool s .older).card, ∀ l ≤ (pool s .fresh).card,
    ∃ (v : H → Kind) (A W L : Finset H),
      (∀ c, (pool s c).card = (pool v c).card) ∧
      A ⊆ pool v .free ∧ W ⊆ pool v .older ∧ L ⊆ pool v .fresh ∧
      A.card = a ∧ W.card = q ∧ L.card = l ∧
      ∀ d : Fin 4, subtotal u b v (fun _ => d) G i A W L ≤ R (a+q) l (spikeW a q l)

def total (u b : ℕ) (s : H → Kind) (R : Rows) :=
  diagonal (pool s .free).card (pool s .older).card (pool s .fresh).card (estimate u b R)

theorem toRows {u b : ℕ} {G : Table H} {s : H → Kind} {i : ℕ} {R : Rows}
    (symm : Symm G) (nz : ∀ s j, 0 ≤ G s j) (cover : Cover u b s G i R) (t : H → Fin 4) :
    profile u b s t G i ≤ total u b s R := by
  rw [total,←diagonalEq]
  apply assemble
  intro A a W w L l
  obtain ⟨v,A',W',L',sizes,a',w',l',ea,ew,el,cert⟩ :=
    cover _ (card_le_card a) _ (card_le_card w) _ (card_le_card l)
  obtain ⟨d,e⟩ := oneProfile u b s t G i A W L
  refine (scaleBill u b s t G nz i A W L).trans ?_
  rw [e,exchange a w l a' w' l' sizes ea.symm ew.symm el.symm u b G symm i d]
  exact mul_le_mul_of_nonneg_left (cert d) (scalarPos ..)

theorem groupedStep {X : Type} {u b : ℕ} (hu : Width u) (p : X → Path)
    (key : X → Fin u) (v : Word44) {F G : Table H}
    (symm : Symm G) (nz : ∀ s j, 0 ≤ G s j)
    (ok : ∀ s, valid b s → ∀ i, i ≤ 65 → ∃ R, Cover u b s G i R ∧ total u b s R ≤ F s i) :
    Step p key v b F G := by
  apply validStep hu p key v nz
  intro s hs t i hi
  obtain ⟨R,c,k⟩ := ok s hs i hi
  exact (toRows symm nz c t).trans k

#print axioms groupedStep
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
