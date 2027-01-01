import SignLogInstalledGridTemplate2752

/-! Count the live completions using only prescribed coordinates.
Recover raw words from an installed table and count its unused preimages. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf Finset OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2752
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable Laws)
open _root_.Uniform2752.Reader.Prep (Tags)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ev_const)
open _root_.Alias29.U2754.Images (request unpackCoefficients install RawTable select gather gather_bij read_installed untouched)
open _root_.Alias29.Contest (footprint)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Windows (biasFactor)
open scoped Classical BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 10000

section
variable {I V E H C : Type} [Fintype I] [Fintype V]

def overlay (free : I → Prop) (base z : I → V) : I → V :=
  fun i => if free i then z i else base i

def compatible (free : I → Prop) (base y : I → V) := ∀ i, ¬ free i → base i = y i

def weight (free : I → Prop) (base y : I → V) : ℕ :=
  if compatible free base y then Fintype.card V ^ Fintype.card {i // ¬ free i} else 0

theorem weight_eq [DecidableEq I] [DecidableEq V] (free : I → Prop) (base y : I → V) :
    Fintype.card {z : I → V // overlay free base z = y} = weight free base y := by
  unfold weight
  by_cases ok : compatible free base y
  · rw [if_pos ok]
    let e : {z : I → V // overlay free base z = y} ≃ ({i // ¬ free i} → V) :=
      { toFun := fun z i => z.val i.val
        invFun := fun u => ⟨fun i => if h : free i then y i else u ⟨i,h⟩, by
          funext i
          by_cases h : free i
          · simp [overlay,h]
          · exact (if_neg h).trans (ok i h)⟩
        left_inv := by
          intro z
          apply Subtype.ext
          funext i
          by_cases h : free i
          · have hi := congrFun z.property i
            simp only [overlay, if_pos h] at hi
            exact (dif_pos h).trans hi.symm
          · exact dif_neg h
        right_inv := by
          intro u
          funext i
          exact dif_neg i.property }
    rw [Fintype.card_congr e, Fintype.card_fun]
  · rw [if_neg ok]
    apply Fintype.card_eq_zero_iff.mpr
    constructor
    intro z
    apply ok
    intro i h
    have hi := congrFun z.property i
    simpa only [overlay, if_neg h] using hi


variable [Fintype E] [Fintype H] [DecidableEq I] [DecidableEq C] [DecidableEq V]

theorem cylinder_count (live : E → Prop) (coin : E → C)
    (free : {e // live e} → I → Prop) (base : {e // live e} → I → V)
    (c : C) (y : I → V) :
    Fintype.card {u : {w : E × (I → V) × H // live w.1} //
      (coin u.val.1, overlay (free ⟨u.val.1,u.property⟩) (base ⟨u.val.1,u.property⟩) u.val.2.1) =
      (c,y)} =
    (∑ u : {e // live e}, if coin u.val = c then weight (free u) (base u) y else 0) *
      Fintype.card H := by
  let fibre := fun u : {e // live e} => {z : I → V // overlay (free u) (base u) z = y}
  let J := {u : {e // live e} // coin u.val = c}
  let e : {u : {w : E × (I → V) × H // live w.1} //
      (coin u.val.1, overlay (free ⟨u.val.1,u.property⟩) (base ⟨u.val.1,u.property⟩) u.val.2.1) =
      (c,y)} ≃ (Σ j : J, fibre j.val) × H :=
    { toFun := fun u =>
        (⟨⟨⟨u.val.val.1,u.val.property⟩,(Prod.mk.inj u.property).1⟩,
          u.val.val.2.1,(Prod.mk.inj u.property).2⟩,u.val.val.2.2)
      invFun := fun t =>
        ⟨⟨(t.1.1.val.val,t.1.2.val,t.2),t.1.1.val.property⟩,
          Prod.ext t.1.1.property t.1.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_sigma]
  congr 1
  unfold J fibre
  simp only [weight_eq]
  rw [← sum_filter]
  symm
  apply sum_subtype
  intro u
  simp

theorem original_count (coin : E → C) (original : E → I → V) (c : C) (y : I → V) :
    Fintype.card {w : E × (I → V) × H // (coin w.1, original w.1) = (c,y)} =
      Fintype.card {e // (coin e,original e) = (c,y)} * Fintype.card (I → V) * Fintype.card H := by
  let e : {w : E × (I → V) × H // (coin w.1, original w.1) = (c,y)} ≃
      {e // (coin e,original e) = (c,y)} × (I → V) × H :=
    ⟨fun w => (⟨w.val.1,w.property⟩,w.val.2),fun t => ⟨(t.1.val,t.2),t.1.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_prod,mul_assoc]
end


section Gates
variable {E K V : Type} [Fintype E] {live : E → Prop} {D : Finset Query}
  (P : Template K V live) (i j : Half)

def Template.mask (D : Finset Query) (u : {e // live e}) (x : D) : Prop :=
  let g := P.gate u i j
  x.val ∈ freeP g.fams g.Δ g.sk

def Template.fixedTable (D : Finset Query) (u : {e // live e}) : Tables D :=
  fun q => (P.gate u i j).T q.val

omit [Fintype E] in
theorem Template.overlay_eq {N : ℕ} (u : {w : LocalPool E D N // active live w}) :
    P.placed i j u = overlay (P.mask i j D ⟨u.val.1,u.property⟩)
      (P.fixedTable i j D ⟨u.val.1,u.property⟩) u.val.2.1 := by
  funext x
  let g := P.gate ⟨u.val.1,u.property⟩ i j
  change completeAt D (freeP g.fams g.Δ g.sk) g.T u.val.2.1 x.val = _
  rw [completeAt, dif_pos x.property]
  by_cases h : x.val ∈ freeP g.fams g.Δ g.sk
  · exact (if_pos h).trans (if_pos (show P.mask i j D ⟨u.val.1,u.property⟩ x from h)).symm
  · exact (if_neg h).trans (if_neg (show ¬ P.mask i j D ⟨u.val.1,u.property⟩ x from h)).symm

variable (coins : E → Coins) (original : E → Half → Half → Tables D)

def Template.prescribed : Prop :=
  ∀ a b c (y : Tables D),
    (∑ u : {e // live e}, if coins u.val = c then
      weight (P.mask a b D u) (P.fixedTable a b D u) y else 0) ≤
      Fintype.card {e // (coins e,original e a b) = (c,y)} * Fintype.card (Tables D)

theorem Template.room_of_prescribed (N : ℕ) (h : P.prescribed coins original) :
    P.room coins original N := by
  rintro a b ⟨c,y⟩
  have lhs := cylinder_count (H := Tp N) live coins (P.mask a b D) (P.fixedTable a b D) c y
  have rhs := original_count (H := Tp N) coins (fun e => original e a b) c y
  have mid := Nat.mul_le_mul_right (Fintype.card (Tp N)) (h a b c y)
  refine le_trans ?_ (le_trans (lhs.le.trans mid) (le_trans rhs.ge ?_))
  · apply le_of_eq
    apply Fintype.card_congr
    refine (Equiv.refl _).subtypeEquiv ?_
    intro u
    rw [Template.overlay_eq]
    rfl
  · exact (Fintype.card_congr (Equiv.refl _)).le

#print axioms weight_eq
#print axioms cylinder_count
#print axioms original_count
#print axioms Template.overlay_eq
#print axioms Template.room_of_prescribed
end Gates

section
variable {A I V C Z B R : Type} [Fintype A] [Fintype I] [Fintype V] [Fintype Z]
  [Fintype B] [Fintype R] [DecidableEq I] [DecidableEq C] [DecidableEq V]

theorem source_count (p : A → ℚ) (coins : Z → C) (put : A → (I → V) → (I → V))
    (c : C) (y : I → V) (raw : A) (site : I → Prop)
    (recover : ∀ r z, put r z = y ↔ r = raw ∧ ∀ i, ¬ site i → z i = y i) :
    Fintype.card {e : B × Tickets p × (I → V) × Z × R //
      (coins e.2.2.2.1, put e.2.1.1 e.2.2.1) = (c,y)} =
      Fintype.card B * (copies p raw * ((Fintype.card V ^ Fintype.card {i // site i}) *
        (Fintype.card {z // coins z = c} * Fintype.card R))) := by
  let T := {z : I → V // ∀ i, ¬ site i → z i = y i}
  let es : T ≃ ({i // site i} → V) :=
    { toFun := fun z i => z.val i.val
      invFun := fun f => ⟨fun i => if h : site i then f ⟨i,h⟩ else y i,
        fun _ h => dif_neg h⟩
      left_inv := by
        intro z
        apply Subtype.ext
        funext i
        by_cases h : site i
        · exact dif_pos h
        · exact (dif_neg h).trans (z.property i h).symm
      right_inv := by
        intro f
        funext i
        exact dif_pos i.property }
  let X := {e : B × Tickets p × (I → V) × Z × R //
    (coins e.2.2.2.1, put e.2.1.1 e.2.2.1) = (c,y)}
  let Y := B × Fin (copies p raw) × T × {z // coins z = c} × R
  let pack : Y → X := fun u =>
    ⟨(u.1,⟨raw,u.2.1⟩,u.2.2.1.val,u.2.2.2.1.val,u.2.2.2.2),
      Prod.ext u.2.2.2.1.property ((recover _ _).mpr ⟨rfl,u.2.2.1.property⟩)⟩
  have inj : Function.Injective pack := by
    rintro ⟨b,k,⟨z,hz⟩,⟨i,hi⟩,r⟩ ⟨b',k',⟨z',hz'⟩,⟨i',hi'⟩,r'⟩ eq
    have h := congrArg Subtype.val eq
    simp only [pack, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    rfl
  have sur : Function.Surjective pack := by
    rintro ⟨⟨b,⟨r,k⟩,z,i,t⟩,h⟩
    obtain ⟨hc,hy⟩ := Prod.mk.inj h
    obtain ⟨rfl,hz⟩ := (recover r z).mp hy
    exact ⟨(b,k,⟨z,hz⟩,⟨i,hc⟩,t),rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective pack ⟨inj,sur⟩)]
  unfold Y
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_congr es, Fintype.card_fun]
end

section Images

variable (D : Finset Query) (sd : BitVec 128) (cover : ∀ b, request sd b ∈ D)

def onSite (e : D) := ∃ b, request sd b = e.val

theorem recover_install (y : Tables D) (r : RawTable) (z : Tables D) :
    install sd D cover r z = y ↔
      r = gather (y ∘ select sd D cover) ∧ ∀ e, ¬ onSite D sd e → z e = y e := by
  constructor
  · rintro rfl
    refine ⟨(read_installed sd D cover r z).symm, fun e he => ?_⟩
    exact (untouched sd D cover r z e (not_exists.mp he)).symm
  · rintro ⟨hr,hz⟩
    have eq := gather_bij.1 ((read_installed sd D cover r z).trans hr)
    funext e
    by_cases h : onSite D sd e
    · obtain ⟨b,hb⟩ := h
      have he : select sd D cover b = e := Subtype.ext hb
      rw [← he]
      exact congrFun eq b
    · exact (untouched sd D cover r z e (not_exists.mp h)).trans (hz e h)

end Images

section Capacity

variable {J Z : Type} [Fintype Z] [DecidableEq J] (T : Tags J Z)
    (a : Adversary SignerLog.sub.sizes) (D : Finset Query) (R : Type) [Fintype R]
    (σ : SecretKey → BitVec 128) (sites : ∀ sk b, request (σ sk) b ∈ D)

def supply (sk : SecretKey) (c : Coins) (y : Tables D) : ℕ :=
  let raw := gather (y ∘ select (σ sk) D (sites sk))
  let S := coinSample a
  Fintype.card (Tickets T.p) *
    (copies (rawMass unpackCoefficients) raw *
      (Fintype.card (BitVec 256) ^ Fintype.card {e // onSite D (σ sk) e} *
        (Fintype.card {t : Tickets S.law.wt // S.out t.1 = c} * Fintype.card R)))

theorem supply_eq (i j : Half) (c : Coins) (y : Tables D) :
    Fintype.card {e : Rows T a D R //
      (coinAt T a D R e,originalAt T a D R σ sites e i j) = (c,y)} =
      supply T a D R σ sites (key i j) c y := by
  let S := coinSample a
  exact source_count (B := Tickets T.p) (R := R) (rawMass unpackCoefficients)
    (fun t : Tickets S.law.wt => S.out t.1)
    (install (σ (key i j)) D (sites (key i j))) c y _
    (onSite D (σ (key i j))) (recover_install D _ (sites (key i j)) y)

variable {K V : Type} (F : J → Failures) (P : Template K V (eligible F T a D R))

theorem room_of_fixed (N : ℕ)
    (balance : ∀ i j c (y : Tables D),
      (∑ u : {e // eligible F T a D R e}, if coinAt T a D R u.val = c then
        weight (P.mask i j D u) (P.fixedTable i j D u) y else 0) ≤
          supply T a D R σ sites (key i j) c y * Fintype.card (Tables D)) :
    P.room (coinAt T a D R) (originalAt T a D R σ sites) N := by
  apply Template.room_of_prescribed
  intro i j c y
  rw [supply_eq T a D R σ sites i j c y]
  exact balance i j c y

#print axioms source_count
#print axioms recover_install
#print axioms supply_eq
#print axioms room_of_fixed
end Capacity
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
