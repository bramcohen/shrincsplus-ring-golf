import SignLogInstalledGridDraw2752

/-! Conjugate the adaptive exchange on each complete usable fibre and
extend it by the identity on the fallback population. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open ShrincsGolf Finset OracleComp
open _root_.Alias29.U2752
open _root_.Alias29.Contest (extend footprint mem_footprint_query_inl mem_footprint_query_inr)
open _root_.Alias29.U2754.Images (request)
open _root_.Uniform2752.Machine.Retained (failed)
open Short2755.Primary.RootGame.Alias29.External.InstallGame (wins)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute coin)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Windows (biasFactor)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
set_option exponentiation.threshold 10000
open _root_.Alias29.U2752.Coupled (Adaptive destFull Cells exchange exchange_bijective fillFree exchange_fill)

variable {Ω K V : Type} {N : ℕ}

private theorem liftPerm {R : Type} (u : Ω → Prop) (f g : Ω → R)
    (p : Equiv.Perm {w // u w}) (hp : ∀ w, f (p w).val = g w.val)
    (h0 : ∀ w, ¬ u w → f w = g w) : ∃ π : Equiv.Perm Ω, ∀ w, f (π w) = g w := by
  let e := Equiv.sumCompl u
  let q := Equiv.sumCongr p (Equiv.refl {w // ¬ u w})
  refine ⟨e.symm.trans (q.trans e), ?_⟩
  intro w
  obtain ⟨x,rfl⟩ := e.surjective w
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  cases x with
  | inl z => exact hp z
  | inr z => exact h0 z.val z.property

abbrev Choices (F : Finset Query) (n : ℕ) :=
  (Cells F → BitVec 256) × Tp n

/-- Multiplicities are carried by the exterior index. The schedule
function is shared, but its values may vary with the tape. -/
structure Fibres (U : Type) (n : ℕ) (table : U → Hash) (tape : U → Tp n)
    (coins : U → Coins) (reads : U → Tp n → Fin n → Option Query) where
  Ext : Type
  free : Ext → Finset Query
  outside : Ext → Hash
  privateCoins : Ext → Coins
  plan : ∀ e, Adaptive (A := BitVec 256) (free e) n
  point : (Σ e, Choices (free e) n) ≃ U
  words : ∀ e z, table (point ⟨e,z⟩) = fillFree (outside e) z.1
  suffix : ∀ e z, tape (point ⟨e,z⟩) = z.2
  fixed : ∀ e z, coins (point ⟨e,z⟩) = privateCoins e
  schedule : ∀ e z, reads (point ⟨e,z⟩) = (plan e).k

theorem Fibres.permute {U : Type} {table : U → Hash} {tape : U → Tp N}
    {coins : U → Coins} {F : U → Finset Query}
    (s : ∀ u, Adaptive (A := BitVec 256) (F u) N)
    (C : Fibres U N table tape coins (fun u => (s u).k)) :
    ∃ p : Equiv.Perm U, ∀ u,
      table (p u) = destFull (s u) (table u) (tape u) ∧ coins (p u) = coins u := by
  let q : Equiv.Perm (Σ e, Choices (C.free e) N) :=
    Equiv.sigmaCongrRight fun e => Equiv.ofBijective _ (exchange_bijective (C.plan e))
  refine ⟨C.point.symm.trans (q.trans C.point), ?_⟩
  intro u
  obtain ⟨⟨e,z⟩,rfl⟩ := C.point.surjective u
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  change table (C.point ⟨e,exchange (C.plan e) z⟩) = _ ∧
    coins (C.point ⟨e,exchange (C.plan e) z⟩) = _
  rw [C.words, C.words, C.suffix, C.fixed, C.fixed]
  refine ⟨?_,rfl⟩
  have h : (s (C.point ⟨e,z⟩)).k = (C.plan e).k := C.schedule e z
  refine (exchange_fill (C.plan e) (C.outside e) z.1 z.2).symm.trans ?_
  funext x
  unfold destFull
  rw [h]

variable {D : Finset Query} (B : Draw Ω K V N D) (i j : Half)

def Draw.planAt (u : {w // B.usable w}) :=
  sched (n := N) (schema (B.layer u)).service (N0 (B.layer u) (N1 (B.gate u i j).fams))
    (B.tree u) (B.labels u) (key i j) (uses_schema (schema (B.layer u)))

abbrev Draw.freeData :=
  Fibres {w // B.usable w} N (fun u => (B.gate u i j).T) B.suffix
    (fun u => B.coins u.val) (fun u => (B.planAt i j u).k)

theorem Draw.free (C : B.freeData i j) :
    ∃ π : Equiv.Perm Ω, ∀ w,
      B.before (π w) i j = B.lastTable w i j ∧ B.coins (π w) = B.coins w := by
  obtain ⟨p,hp⟩ := Fibres.permute (B.planAt i j) C
  have h : ∃ π : Equiv.Perm Ω, ∀ w,
      (B.before (π w) i j, B.coins (π w)) = (B.lastTable w i j, B.coins w) := by
    refine liftPerm B.usable (fun w => (B.before w i j, B.coins w))
      (fun w => (B.lastTable w i j, B.coins w)) p ?_ ?_
    · intro u
      apply Prod.ext
      · change B.before (p u).val i j = B.lastTable u.val i j
        rw [Draw.before, dif_pos (p u).property, Draw.lastTable, dif_pos u.property]
        exact congrArg (fun h : Hash => fun x : D => h x.val) (hp u).1
      · exact (hp u).2
    · intro w hw
      simp only [Draw.before, Draw.lastTable, dif_neg hw]
  exact h.imp fun π hπ w => Prod.mk.inj (hπ w)

#print axioms Fibres.permute
#print axioms Draw.free
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
