import SignLogInstalledGridLocal2752

/-! Match the live portion by fibre counts and freely refill each gate on D. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf Finset
open _root_.Alias29.U2752
open _root_.Alias29.U2754.Images (RawTable gather request unpackCoefficients install select gather_bij read_installed untouched)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open _root_.Alias29.U2752.Coupled (Adaptive Cells dest destFull dest_at dest_same dest_fresh exchange exchange_bijective)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 10000


variable {Ω U C Y : Type} [Fintype Ω]

private theorem matchEmbedding [Fintype U] [DecidableEq Y] (f : U → Y) (g : Ω → Y)
    (room : ∀ y, Fintype.card {u // f u = y} ≤ Fintype.card {w // g w = y}) :
    ∃ e : U ↪ Ω, ∀ u, g (e u) = f u := by
  have sub (y : Y) : Nonempty ({u // f u = y} ↪ {w // g w = y}) :=
    Function.Embedding.nonempty_of_card_le (room y)
  let pick (y : Y) := Classical.choice (sub y)
  let out (u : U) := pick (f u) ⟨u,rfl⟩
  refine ⟨⟨fun u => (out u).val, ?_⟩,fun u => (out u).property⟩
  intro u v h
  have eq : f u = f v :=
    (out u).property.symm.trans ((congrArg g h).trans (out v).property)
  have aux (y z : Y) (e : y = z) (a : {u // f u = y}) (b : {u // f u = z})
      (same : (pick y a).val = (pick z b).val) : a.val = b.val := by
    subst z
    exact congrArg Subtype.val ((pick y).injective (Subtype.ext same))
  exact aux _ _ eq ⟨u,rfl⟩ ⟨v,rfl⟩ h

omit [Fintype Ω] in
private theorem extendPartial (index : U ↪ Ω) (e : U ↪ Ω) (coin : Ω → C)
    (agree : ∀ u, coin (e u) = coin (index u)) (s : Finset U) :
    ∃ π : Equiv.Perm Ω, (∀ w, coin (π w) = coin w) ∧ ∀ u ∈ s, π (index u) = e u := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,fun _ => rfl,by simp⟩
  | @insert u s hu ih =>
    obtain ⟨π,hπ,ok⟩ := ih
    refine ⟨π.trans (Equiv.swap (π (index u)) (e u)), ?_, ?_⟩
    · intro w
      by_cases h : π w = π (index u)
      · rw [Equiv.trans_apply,h,Equiv.swap_apply_left,agree,π.injective h]
      by_cases k : π w = e u
      · rw [Equiv.trans_apply,k,Equiv.swap_apply_right,hπ,← agree,← k,hπ]
      rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne h k,hπ]
    · intro v hv
      rcases mem_insert.mp hv with rfl | hit
      · exact Equiv.swap_apply_left _ _
      have ne : v ≠ u := fun eq => hu (eq ▸ hit)
      have h : π (index v) ≠ π (index u) := fun eq => ne (index.injective (π.injective eq))
      have k : π (index v) ≠ e u := fun eq => ne (e.injective ((ok v hit).symm.trans eq))
      rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne h k,ok v hit]

theorem fillFallback [DecidableEq C] [DecidableEq Y] (live : Ω → Prop) (coin : Ω → C)
    (placed : {w // live w} → Y) (physical : Ω → Y)
    (room : ∀ y : C × Y, Fintype.card {u // (coin u.val, placed u) = y} ≤
      Fintype.card {w // (coin w, physical w) = y}) :
    ∃ π : Equiv.Perm Ω, (∀ w, coin (π w) = coin w) ∧
      ∀ u : {w // live w}, physical (π u.val) = placed u := by
  let index : {w // live w} ↪ Ω := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨e,he⟩ := matchEmbedding (fun u : {w // live w} => (coin u.val, placed u))
    (fun w => (coin w,physical w)) room
  obtain ⟨π,c,h⟩ := extendPartial index e coin (fun u => (Prod.mk.inj (he u)).1) univ
  refine ⟨π,c,fun u => ?_⟩
  exact (congrArg physical (h u (mem_univ u))).trans (Prod.mk.inj (he u)).2

variable {D F : Finset Query} {N : ℕ}

def completeAt (D F : Finset Query) (base : Hash) (z : Tables D) (q : Query) : BitVec 256 :=
  if h : q ∈ D then if q ∈ F then z ⟨q,h⟩ else base q else base q

theorem complete_outside (base : Hash) (z : Tables D) (q : Query) (off : q ∉ F) :
    completeAt D F base z q = base q := by
  simp [completeAt, off]

def switchWords (D : Finset Query) (s : Plan F N) : Equiv.Perm (Choices D N) :=
  Equiv.ofBijective _ (exchange_bijective (restrictPlan D s))

theorem complete_switch (base : Hash) (s : Plan F N) (x : Choices D N) (e : D) :
    completeAt D F base (switchWords D s x).1 e.val =
      destFull s (completeAt D F base x.1) x.2 e.val := by
  have eq : (switchWords D s x).1 e = dest (restrictPlan D s) x.1 x.2 e := rfl
  by_cases hit : ∃ j, s.k x.2 j = some e.val
  · obtain ⟨j,hj⟩ := hit
    have here : (restrictPlan D s).k x.2 j = some e.val := (clip_eq _ _).mpr ⟨hj,e.property⟩
    have free := s.inN x.2 j _ hj
    rw [dest_fresh s _ x.2 hj, completeAt, dif_pos e.property, if_pos free]
    exact eq.trans (dest_at _ _ _ here e.property)
  · have no := not_exists.mp hit
    have none : ¬ ∃ j, (restrictPlan D s).k x.2 j = some e.val := by
      rintro ⟨j,hj⟩
      exact no j ((clip_eq _ _).mp hj).1
    have fixed : (switchWords D s x).1 e = x.1 e := by
      rw [eq]
      unfold dest
      rw [dif_neg none]
    rw [dest_same s _ x.2 no]
    simp only [completeAt, dif_pos e.property, fixed]

theorem switchRows {E : Type} (p : E → Equiv.Perm (Choices D N)) :
    ∃ π : Equiv.Perm (E × Choices D N), ∀ e x, π (e,x) = (e,p e x) := by
  exact ⟨⟨fun w => (w.1, p w.1 w.2), fun w => (w.1,(p w.1).symm w.2),
    fun w => by simp, fun w => by simp⟩,fun _ _ => rfl⟩


variable {sz : Sizes} {K V : Type}

def refill (g : ReaderGateP sz K V) (z : Tables D) : ReaderGateP sz K V :=
  { g with
    T := completeAt D (freeP g.fams g.Δ g.sk) g.T z
    place := by
      have gd := gate_disj4 g.U g.R g.Q g.zavail g.M g.hid g.vs g.fi g.vo g.un g.pl g.Δ g.rs g.us
      refine ((place_fill_iff g.fams g.Δ g.bg g.sk gd g.T (fun q _ => placed_fixed g q)
        (completeAt D (freeP g.fams g.Δ g.sk) g.T z)).mpr ?_).1
      intro q off
      rw [placed_fixed g q]
      exact complete_outside g.T z q off }

#print axioms fillFallback
#print axioms complete_switch
#print axioms switchRows
#print axioms refill
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
