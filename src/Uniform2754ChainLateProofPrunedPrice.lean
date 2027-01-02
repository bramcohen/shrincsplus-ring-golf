import Uniform2754HighSourceProducer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
section
open Cover Finset Contacts
section
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
variable {n : ℕ} {xs : List (Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)} {t : ℕ}

def body (a : Tile) : Bool :=
  !decide (a.1 ≤ 9 ∧ (a.2 = 0 ∨ a.2 = size a.1))

def core (xs : List (Mark (Fin n))) := xs.filter (body ∘ forget)

theorem roleList (e : Complete f p t 11 xs) : (xs.map role).Nodup := by
  have inj := roleUnique (f:=f) (p:=p) (t:=t) xs.get
    (fun i => (Band.Trail.after _ e _ (List.get_mem xs i)).1)
    (Band.injectLeft e) (Band.inject e)
  rw [List.nodup_iff_injective_get]
  intro i j eq
  apply Fin.ext
  exact congrArg (fun q : Fin xs.length => q.val) (inj (a₁:=⟨i.val,by simpa using i.isLt⟩)
    (a₂:=⟨j.val,by simpa using j.isLt⟩) (by simpa using eq))

theorem keyList (e : Complete f p t 11 xs) : ((core xs).map Mark.key).Nodup := by
  have sub : (core xs).Sublist xs := List.filter_sublist
  have nod := (roleList e).sublist (sub.map role)
  have eq : (core xs).map role = ((core xs).map Mark.key).map (Sum.inl (β:=Bool)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a h
    have ok := (List.mem_filter.mp h).2
    simp [Function.comp,body,forget] at ok
    simp [role,Function.comp]
    split_ifs <;> simp_all
  rw [eq] at nod
  exact nod.of_map _

theorem lengthPartition {α : Type} (P : α → Bool) (l : List α) :
    (l.filter P).length + (l.filter (fun x => !(P x))).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : P a <;> simp [h] <;> omega

theorem keepLength (e : Complete f p t 11 xs) : xs.length - 2 ≤ (core xs).length := by
  let P := body ∘ (forget (H:=Fin n))
  let removed := xs.filter (fun x => !(P x))
  have sub : removed.Sublist xs := List.filter_sublist
  have nod := (roleList e).sublist (sub.map role)
  have inc : (removed.map role).toFinset ⊆
      (univ : Finset Bool).image (Sum.inr (α:=Fin n)) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    have ok := (List.mem_filter.mp ha).2
    simp [P,body,forget] at ok
    have ok := of_decide_eq_true ok
    simp [role,ok.1]
    split_ifs <;> simp_all
  have u := (card_le_card inc).trans card_image_le
  rw [List.toFinset_card_of_nodup nod,List.length_map,card_univ,Fintype.card_bool] at u
  have v : (core xs).length + removed.length = xs.length :=
    lengthPartition P xs
  omega
#print axioms keyList
#print axioms keepLength
end

open scoped Classical
variable {n : ℕ} {xs : List (Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)} {t : ℕ}

def kept (m : ℕ) (ys : List (Mark (Fin n))) := (core ys).take (m-2)
def labels (m : ℕ) (g : List Tile) := (g.filter body).take (m-2)

theorem sameLabels (m : ℕ) (ys : List (Mark (Fin n))) :
    (kept m ys).map forget = labels m (ys.map forget) := by
  have eq : (core ys).map forget = (ys.map forget).filter body := by
    unfold core
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      cases h : body (forget a) <;> simp [Function.comp,h,ih]
  unfold kept labels
  rw [List.map_take,eq]

theorem keptCode (e : Complete f p t 11 xs) (m : ℕ) (hm : xs.length=m) :
    owners (kept m xs) ∈ (univ : Finset (Fin n)).powersetCard (m-2) ∧
    ∃ σ : Equiv.Perm (Fin (m-2)), keys (owners (kept m xs)) σ=(kept m xs).map Mark.key := by
  have len : (kept m xs).length=m-2 := by
    rw [kept,List.length_take,min_eq_left (hm ▸ keepLength e)]
  have nd : ((kept m xs).map Mark.key).Nodup :=
    (keyList e).sublist ((List.take_sublist _ _).map _)
  have s : (owners (kept m xs)).card = m-2 := by
    rw [show owners (kept m xs) = ((kept m xs).map Mark.key).toFinset by ext a; simp [owners],List.toFinset_card_of_nodup nd,List.length_map,len]
  exact ⟨mem_powersetCard.mpr ⟨subset_univ _,s⟩,
    encodeKeys _ _ (by simp [len]) (fun a => by simp [owners]) (by simp [s,len])⟩

theorem member {a : Mark (Fin n)} {m : ℕ} (h : a ∈ kept m xs) : a ∈ xs :=
  (List.mem_filter.mp (List.mem_of_mem_take h)).1
#print axioms keptCode
#print axioms sameLabels
end

open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable (k : Fin 3) {n i m : ℕ} (x : Ticket)
theorem fixedPruned (Q : ℚ) (nonneg : 0≤Q) (A : Bucket n → Prop) (g : List Cover.Tile)
    (rate : Fin n → ℚ)
    (each : ∀ b xs, A b → realization k x i 11 b xs → xs.map Cover.forget=g →
      probability (fun b => A b ∧ shape k (Event.path k x) i (kept g.length xs) b) ≤
        Q * ∏ a ∈ owners (kept g.length xs), rate a)
    (pos : ∀ a, 0≤rate a) :
    probability (shapeEvent k x i 11 A g) ≤ Q * orderedCost univ rate (g.length-2) := by
  let B := fun S (σ : Equiv.Perm (Fin (g.length-2))) (b : Bucket n) =>
    A b ∧ ∃ xs, realization k x i 11 b xs ∧ xs.map Cover.forget=g ∧
      owners (kept g.length xs)=S ∧ keys S σ=(kept g.length xs).map Cover.Mark.key
  apply orderedUnion _ _ _ _ _ B
  · dsimp only [B]
    rintro b ⟨a,xs,e,v⟩
    have z := keptCode e g.length (by rw [←v,List.length_map])
    obtain ⟨σ,q⟩ := z.2
    exact ⟨_,z.1,σ,a,xs,e,v,rfl,q⟩
  intro S hS σ
  by_cases t : ∃ b, B S σ b
  · obtain ⟨b,a,xs,e,v,q,keysEq⟩ := t
    have bound := each b xs a e v
    rw [q] at bound
    refine le_trans ?_ bound
    apply probMono
    rintro c ⟨d,ys,f,l,_,eq⟩
    have same : kept g.length xs = kept g.length ys := uniqueMarks (by rw [sameLabels,sameLabels,v,l]) (keysEq.symm.trans eq)
    rw [same]
    exact ⟨d,fun _ hm => (Cover.Band.Trail.after _ f _ (member hm)).1.2.2.2⟩
  have zero : probability (B S σ)=0 := by simp [probability,avg,Masks.ind,not_exists.mp t]
  rw [zero]
  exact mul_nonneg nonneg (prod_nonneg (fun a _ => pos a))

theorem bySizePruned (Q : ℚ) (nonneg : 0≤Q) (A : Bucket n → Prop)
    (rate : Fin n → ℚ)
    (each : ∀ b xs, A b → realization k x i 11 b xs → xs.length=m →
      probability (fun b => A b ∧ shape k (Event.path k x) i (kept m xs) b) ≤
        Q * ∏ a ∈ owners (kept m xs), rate a)
    (pos : ∀ a, 0≤rate a) :
    probability (bySize k x i 11 m A) ≤
      (templates 11 m).card * (Q * orderedCost univ rate (m-2)) := by
  let s := (templates 11 m).filter (fun g => g.length=m)
  have nn : 0≤orderedCost univ rate (m-2) := by
    unfold orderedCost subsetCost
    exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => prod_nonneg (fun a _ => pos a)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show s.card ≤ (templates 11 m).card from card_filter_le ..))
    (mul_nonneg nonneg nn))
  rw [←nsmul_eq_mul,←sum_const]
  apply bucketUnion _ s (shapeEvent k x i 11 A)
  · rintro b ⟨a,xs,e,rfl⟩
    exact ⟨xs.map Cover.forget,mem_filter.mpr ⟨List.mem_toFinset.mpr (Cover.enumerated e (by decide)),
      List.length_map _⟩,a,xs,e,rfl⟩
  intro g hg
  have len := (mem_filter.mp hg).2
  have cost := fixedPruned k (i:=i) x Q nonneg A g rate
    (fun b xs a e r => by rw [len]; exact each b xs a e (by rw [←len,←r,List.length_map])) pos
  rw [len] at cost
  exact cost
#print axioms bySizePruned
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
