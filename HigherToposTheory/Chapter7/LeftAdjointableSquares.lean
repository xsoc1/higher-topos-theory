module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy
public import Mathlib.CategoryTheory.Adjunction.Mates

import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter5.AdjunctionOppositeInterval
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.FirstOuterHornFilling
import all LeanFormalizations.Quasicategories.LastOuterHornFilling
import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Left Adjointable Squares and the Correspondence Criterion (HTT 7.3.1.1, 7.3.1.2, 7.3.1.3)

Formalization of **HTT Definition 7.3.1.1**, **HTT Definition 7.3.1.2**, and
**HTT Remark 7.3.1.3** (April 9, 2017,
[PDF pp. 768–769](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=768),
printed pp. 750–751):

1. **Section 1 (HTT Definition `7.3.1.1`: Left adjointable squares of ordinary categories)**:
   - `pushPullTransform`: the push-pull (Beck–Chevalley mate) transformation
     `γ : p_* ⋙ q^* ⟶ q'^* ⋙ p'_*` associated to a natural transformation
     `η : q'_* ⋙ p_* ⟶ p'_* ⋙ q_*` and adjunctions `adj : q^* ⊣ q_*`, `adj' : q'^* ⊣ q'_*`,
     identified with `(mateEquiv adj' adj).symm η`.
   - `IsLeftAdjointable`: a commuting square `η : q'_* ⋙ p_* ≅ p'_* ⋙ q_*` of ordinary categories
     is left adjointable if `q_*` and `q'_*` admit left adjoints whose push-pull transformation is
     an isomorphism.
   - `isLeftAdjointable_iff_isIso_pushPullTransform`: independence of the choice of left adjoints.
   - Closure under horizontal identities (`isLeftAdjointable_id_horizontal`), equivalences
     (`isLeftAdjointable_of_isEquivalence`), and pasting of squares along `p_*` or `q_*`
     (`isLeftAdjointable_paste_horizontal`, `isLeftAdjointable_paste_vertical`).
2. **Section 2 (HTT Definition `7.3.1.2`: Left adjointable squares of ∞-categories)**:
   - `homotopyNatTransOfHomotopy` / `homotopyNatIsoOfHomotopy`: natural transformation (resp.
     isomorphism) on homotopy categories induced by a simplicial homotopy `H : SSet.Homotopy`.
   - `IsLeftAdjointableSquare` and `IsLeftAdjointableHomotopySquare`: a homotopy-commutative square
     of quasicategories is left adjointable iff its associated square of homotopy categories is
     left adjointable in the sense of Definition `7.3.1.1`.
3. **Section 3 (HTT Remark `7.3.1.3`: Cartesian / coCartesian correspondence criterion)**:
   - Given `P : M' ⟶ M` and `f : M ⟶ Δ[1]` with both `f` and `P ≫ f` Cartesian fibrations,
     let `D = f⁻¹{0}`, `C = f⁻¹{1}`, `D' = (P ≫ f)⁻¹{0}`, `C' = (P ≫ f)⁻¹{1}` be the strict fibers
     (`correspondenceFiber`), let `p_* : D' ⟶ D` and `p'_* : C' ⟶ C` be the fiber restrictions of
     `P`, and let `q_* : C ⟶ D`, `q'_* : C' ⟶ D'` be associated right functors.
   - `correspondenceMate`: constructs the canonical natural transformation
     `α : mapHomotopyCategory q'_* ⋙ mapHomotopyCategory p_* ⟶ mapHomotopyCategory p'_* ⋙ mapHomotopyCategory q_*`
     on homotopy categories.
   - `isIso_correspondenceMate_iff_preservesCartesian`: `IsIso α` if and only if `P` carries
     `(P ≫ f)`-Cartesian edges of `M'` to `f`-Cartesian edges of `M`.
   - When `P` preserves Cartesian edges (yielding `correspondenceMateIso`) and both `f` and
     `P ≫ f` are also coCartesian fibrations (with associated left functors `q^*`, `q'^*` and
     homotopy-category adjunctions `correspondenceHomotopyAdjunction`):
     - `correspondencePushPull_factorization`: the push-pull component
       `γ_{D₀} : q^*(p_*(D₀)) ⟶ p'_*(q'^*(D₀))` is uniquely characterized in `M.HomotopyCategory`
       by the triangle `ψ ≫ iC(γ_{D₀}) = P(φ)` (the exact 2-simplex of HTT Remark `7.3.1.3`).
     - `isLeftAdjointable_correspondence_iff_preservesCocartesian`: the induced square of homotopy
       categories is left adjointable (HTT Definitions `7.3.1.1`/`7.3.1.2`) if and only if `P`
       carries `(P ≫ f)`-coCartesian edges of `M'` to `f`-coCartesian edges of `M`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial

namespace HigherToposTheory

/-! ### Section 1: Left Adjointable Squares of Ordinary Categories (HTT Definition 7.3.1.1) -/

section OrdinaryLeftAdjointable

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C' : Type u₁} [Category.{v₁} C']
variable {D' : Type u₂} [Category.{v₂} D']
variable {C : Type u₃} [Category.{v₃} C]
variable {D : Type u₄} [Category.{v₄} D]

/-- The push-pull transformation (Beck–Chevalley mate)
`γ : p_* ⋙ q^* ⟶ q'^* ⋙ p'_*` associated to a square of categories
```
C' --q'_*--> D'
|             |
p'_*          p_*
v             v
C  --q_*---> D
```
commuting via `η : q'_* ⋙ p_* ⟶ p'_* ⋙ q_*` and left adjoints `adj : q^* ⊣ q_*` and
`adj' : q'^* ⊣ q'_*`. In HTT §7.3.1 notation (printed p. 750), this is the composite
`q^* p_* → q^* p_* q'_* q'^* → q^* q_* p'_* q'^* → p'_* q'^*`. -/
@[expose]
def pushPullTransform {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D} {q : C ⥤ D}
    {qL : D ⥤ C} {q'L : D' ⥤ C'} (adj : qL ⊣ q) (adj' : q'L ⊣ q')
    (η : q' ⋙ p ⟶ p' ⋙ q) : p ⋙ qL ⟶ q'L ⋙ p' where
  app X :=
    qL.map (p.map (adj'.unit.app X)) ≫
      qL.map (η.app (q'L.obj X)) ≫
      adj.counit.app (p'.obj (q'L.obj X))
  naturality X Y f := by
    dsimp only [Functor.comp_obj, Functor.comp_map]
    calc
      qL.map (p.map f) ≫
          (qL.map (p.map (adj'.unit.app Y)) ≫
            qL.map (η.app (q'L.obj Y)) ≫ adj.counit.app (p'.obj (q'L.obj Y)))
        = qL.map (p.map (f ≫ adj'.unit.app Y)) ≫
            qL.map (η.app (q'L.obj Y)) ≫ adj.counit.app (p'.obj (q'L.obj Y)) := by
          simp only [Functor.map_comp, Category.assoc]
      _ = qL.map (p.map (adj'.unit.app X ≫ q'.map (q'L.map f))) ≫
            qL.map (η.app (q'L.obj Y)) ≫ adj.counit.app (p'.obj (q'L.obj Y)) := by
          have hu := adj'.unit.naturality f
          dsimp only [Functor.id_map, Functor.comp_map] at hu
          rw [hu]
      _ = qL.map (p.map (adj'.unit.app X)) ≫
            qL.map ((q' ⋙ p).map (q'L.map f) ≫ η.app (q'L.obj Y)) ≫
            adj.counit.app (p'.obj (q'L.obj Y)) := by
          simp only [Functor.map_comp, Functor.comp_map, Category.assoc]
      _ = qL.map (p.map (adj'.unit.app X)) ≫
            qL.map (η.app (q'L.obj X) ≫ (p' ⋙ q).map (q'L.map f)) ≫
            adj.counit.app (p'.obj (q'L.obj Y)) := by
          rw [η.naturality (q'L.map f)]
      _ = qL.map (p.map (adj'.unit.app X)) ≫
            qL.map (η.app (q'L.obj X)) ≫
            (qL.map (q.map (p'.map (q'L.map f))) ≫ adj.counit.app (p'.obj (q'L.obj Y))) := by
          simp only [Functor.map_comp, Functor.comp_map, Category.assoc]
      _ = qL.map (p.map (adj'.unit.app X)) ≫
            qL.map (η.app (q'L.obj X)) ≫
            adj.counit.app (p'.obj (q'L.obj X)) ≫ p'.map (q'L.map f) := by
          have hc := adj.counit.naturality (p'.map (q'L.map f))
          dsimp only [Functor.id_map, Functor.comp_map] at hc
          rw [hc]
      _ = (qL.map (p.map (adj'.unit.app X)) ≫
            qL.map (η.app (q'L.obj X)) ≫ adj.counit.app (p'.obj (q'L.obj X))) ≫
            p'.map (q'L.map f) := by
          simp only [Category.assoc]

@[simp]
theorem pushPullTransform_app {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D} {q : C ⥤ D}
    {qL : D ⥤ C} {q'L : D' ⥤ C'} (adj : qL ⊣ q) (adj' : q'L ⊣ q')
    (η : q' ⋙ p ⟶ p' ⋙ q) (X : D') :
    (pushPullTransform adj adj' η).app X =
      qL.map (p.map (adj'.unit.app X)) ≫
        qL.map (η.app (q'L.obj X)) ≫
        adj.counit.app (p'.obj (q'L.obj X)) :=
  rfl

/-- `pushPullTransform` coincides with Mathlib's Beck–Chevalley mate `(mateEquiv adj' adj).symm`. -/
theorem pushPullTransform_eq_mateEquiv_symm {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D}
    {q : C ⥤ D} {qL : D ⥤ C} {q'L : D' ⥤ C'} (adj : qL ⊣ q) (adj' : q'L ⊣ q')
    (η : q' ⋙ p ⟶ p' ⋙ q) :
    pushPullTransform adj adj' η =
      (mateEquiv adj' adj).symm (TwoSquare.mk q' p' p q η) := by
  ext X
  simp [pushPullTransform, mateEquiv, TwoSquare.mk]

/-- Universal characterization of `pushPullTransform` via the adjunction `homEquiv`s:
`adj.homEquiv (p_*.obj X) (p'_*.obj (q'^*.obj X)) ((pushPullTransform adj adj' η).app X) =
  p_*.map (adj'.unit.app X) ≫ η.app (q'^*.obj X)`. -/
theorem adj_homEquiv_pushPullTransform {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D}
    {q : C ⥤ D} {qL : D ⥤ C} {q'L : D' ⥤ C'} (adj : qL ⊣ q) (adj' : q'L ⊣ q')
    (η : q' ⋙ p ⟶ p' ⋙ q) (X : D') :
    adj.homEquiv (p.obj X) (p'.obj (q'L.obj X)) ((pushPullTransform adj adj' η).app X) =
      p.map (adj'.unit.app X) ≫ η.app (q'L.obj X) := by
  rw [pushPullTransform_app, Adjunction.homEquiv_unit]
  simp only [Functor.map_comp]
  have hu := adj.unit.naturality (p.map (adj'.unit.app X) ≫ η.app (q'L.obj X))
  dsimp only [Functor.id_map, Functor.comp_map] at hu
  have h1 : adj.unit.app (p.obj X) ≫ q.map (qL.map (p.map (adj'.unit.app X))) ≫
      q.map (qL.map (η.app (q'L.obj X))) =
      (p.map (adj'.unit.app X) ≫ η.app (q'L.obj X)) ≫ adj.unit.app (q.obj (p'.obj (q'L.obj X))) := by
    rw [← q.map_comp, ← qL.map_comp]
    exact hu.symm
  rw [← Category.assoc (q.map (qL.map (p.map (adj'.unit.app X)))), ← Category.assoc, h1,
    Category.assoc]
  have htri := adj.right_triangle_components (p'.obj (q'L.obj X))
  dsimp only [Functor.comp_obj, Functor.id_obj] at htri ⊢
  rw [htri, Category.comp_id]

/-- **HTT Definition 7.3.1.1.** A square of ordinary categories
```
C' --q'_*--> D'
|             |
p'_*          p_*
v             v
C  --q_*---> D
```
commuting up to a specified isomorphism `η : q'_* ⋙ p_* ≅ p'_* ⋙ q_*` is *left adjointable*
if `q_*` and `q'_*` admit left adjoints `q^*` and `q'^*` and the associated push-pull
transformation `γ : p_* ⋙ q^* ⟶ q'^* ⋙ p'_*` is an isomorphism of functors. -/
@[expose]
def IsLeftAdjointable {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D} {q : C ⥤ D}
    (η : q' ⋙ p ≅ p' ⋙ q) : Prop :=
  ∃ (qL : D ⥤ C) (q'L : D' ⥤ C') (adj : qL ⊣ q) (adj' : q'L ⊣ q'),
    IsIso (pushPullTransform adj adj' η.hom)

/-- Comparison of `pushPullTransform` under changing the chosen left adjoints `q^* ⊣ q_*` and
`q'^* ⊣ q'_*`. -/
private theorem pushPullTransform_change_adjoints {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D}
    {q : C ⥤ D} {q₁ q₂ : D ⥤ C} {q'₁ q'₂ : D' ⥤ C'}
    (adj₁ : q₁ ⊣ q) (adj₂ : q₂ ⊣ q) (adj'₁ : q'₁ ⊣ q') (adj'₂ : q'₂ ⊣ q')
    (η : q' ⋙ p ⟶ p' ⋙ q) :
    pushPullTransform adj₂ adj'₂ η =
      Functor.whiskerLeft p (adj₁.leftAdjointUniq adj₂).inv ≫
        pushPullTransform adj₁ adj'₁ η ≫
        Functor.whiskerRight (adj'₁.leftAdjointUniq adj'₂).hom p' := by
  ext X
  apply (adj₂.homEquiv (p.obj X) (p'.obj (q'₂.obj X))).injective
  rw [adj_homEquiv_pushPullTransform]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rw [Adjunction.homEquiv_unit, Functor.map_comp, Functor.map_comp, ← Category.assoc,
    ← Category.assoc]
  have h1 : adj₂.unit.app (p.obj X) ≫ q.map ((adj₁.leftAdjointUniq adj₂).inv.app (p.obj X)) =
      adj₁.unit.app (p.obj X) := by
    change adj₂.unit.app (p.obj X) ≫ q.map ((adj₂.leftAdjointUniq adj₁).hom.app (p.obj X)) = _
    simp
  rw [h1, ← adj₁.homEquiv_unit]
  dsimp only [Functor.comp_obj]
  rw [adj_homEquiv_pushPullTransform, Category.assoc]
  have hnat := η.naturality ((adj'₁.leftAdjointUniq adj'₂).hom.app X)
  dsimp only [Functor.comp_map] at hnat
  rw [← hnat, ← Category.assoc, ← p.map_comp]
  have h2 : adj'₁.unit.app X ≫ q'.map ((adj'₁.leftAdjointUniq adj'₂).hom.app X) =
      adj'₂.unit.app X := by
    simp
  rw [h2]

/-- Independence of choice of left adjoints in **HTT Definition 7.3.1.1**: given any left adjoints
`adj : q^* ⊣ q_*` and `adj' : q'^* ⊣ q'_*`, the square `η` is left adjointable if and only if
`pushPullTransform adj adj' η.hom` is a natural isomorphism. -/
theorem isLeftAdjointable_iff_isIso_pushPullTransform {p' : C' ⥤ C} {q' : C' ⥤ D'}
    {p : D' ⥤ D} {q : C ⥤ D} {qL : D ⥤ C} {q'L : D' ⥤ C'}
    (adj : qL ⊣ q) (adj' : q'L ⊣ q') (η : q' ⋙ p ≅ p' ⋙ q) :
    IsLeftAdjointable η ↔ IsIso (pushPullTransform adj adj' η.hom) := by
  constructor
  · rintro ⟨q₁, q'₁, adj₁, adj'₁, hIso⟩
    rw [pushPullTransform_change_adjoints adj₁ adj adj'₁ adj' η.hom]
    infer_instance
  · intro hIso
    exact ⟨qL, q'L, adj, adj', hIso⟩

/-- A horizontal identity square (`p'_* = 𝟭 C`, `p_* = 𝟭 D`, `q'_* = q_*`) is left adjointable
whenever `q_*` admits a left adjoint. -/
theorem isLeftAdjointable_id_horizontal {q : C ⥤ D} {qL : D ⥤ C} (adj : qL ⊣ q) :
    IsLeftAdjointable (q.rightUnitor ≪≫ q.leftUnitor.symm) := by
  rw [isLeftAdjointable_iff_isIso_pushPullTransform adj adj]
  have hEq : pushPullTransform adj adj (q.rightUnitor ≪≫ q.leftUnitor.symm).hom =
      qL.leftUnitor.hom ≫ qL.rightUnitor.inv := by
    ext X
    dsimp [pushPullTransform]
    simp [Category.id_comp, Category.comp_id]
  rw [hEq]
  infer_instance

/-- Any square where `q_*` and `q'_*` are equivalences of categories is left adjointable. -/
theorem isLeftAdjointable_of_isEquivalence {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D}
    {q : C ⥤ D} [q.IsEquivalence] [q'.IsEquivalence]
    (η : q' ⋙ p ≅ p' ⋙ q) :
    IsLeftAdjointable η := by
  let e := q.asEquivalence
  let e' := q'.asEquivalence
  rw [isLeftAdjointable_iff_isIso_pushPullTransform e.symm.toAdjunction e'.symm.toAdjunction]
  have : ∀ X : D', IsIso ((pushPullTransform e.symm.toAdjunction e'.symm.toAdjunction η.hom).app X) := by
    intro X
    rw [pushPullTransform_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- Horizontal pasting of left adjointable squares is left adjointable:
given squares `η₁ : q''_* ⋙ p₁_* ≅ p'₁_* ⋙ q'_*` and `η₂ : q'_* ⋙ p₂_* ≅ p'₂_* ⋙ q_*`,
their horizontal composite `q''_* ⋙ (p₁_* ⋙ p₂_*) ≅ (p'₁_* ⋙ p'₂_*) ⋙ q_*` is left adjointable. -/
theorem isLeftAdjointable_paste_horizontal
    {C'' : Type*} [Category C''] {D'' : Type*} [Category D'']
    {p'₁ : C'' ⥤ C'} {p'₂ : C' ⥤ C} {p₁ : D'' ⥤ D'} {p₂ : D' ⥤ D}
    {q'' : C'' ⥤ D''} {q' : C' ⥤ D'} {q : C ⥤ D}
    (η₁ : q'' ⋙ p₁ ≅ p'₁ ⋙ q') (η₂ : q' ⋙ p₂ ≅ p'₂ ⋙ q)
    (h₁ : IsLeftAdjointable η₁) (h₂ : IsLeftAdjointable η₂) :
    IsLeftAdjointable
      ((Functor.associator q'' p₁ p₂).symm ≪≫
        Functor.isoWhiskerRight η₁ p₂ ≪≫
        Functor.associator p'₁ q' p₂ ≪≫
        Functor.isoWhiskerLeft p'₁ η₂ ≪≫
        (Functor.associator p'₁ p'₂ q).symm) := by
  obtain ⟨q'L, q''L, adj', adj'', hIso₁⟩ := h₁
  obtain ⟨qL, q'L₂, adj, adj'₂, hIso₂⟩ := h₂
  have hIso₂' : IsIso (pushPullTransform adj adj' η₂.hom) :=
    (isLeftAdjointable_iff_isIso_pushPullTransform adj adj' η₂).1 ⟨qL, q'L₂, adj, adj'₂, hIso₂⟩
  rw [isLeftAdjointable_iff_isIso_pushPullTransform adj adj'']
  have hComp : pushPullTransform adj adj''
      ((Functor.associator q'' p₁ p₂).symm ≪≫
        Functor.isoWhiskerRight η₁ p₂ ≪≫
        Functor.associator p'₁ q' p₂ ≪≫
        Functor.isoWhiskerLeft p'₁ η₂ ≪≫
        (Functor.associator p'₁ p'₂ q).symm).hom =
      (Functor.associator p₁ p₂ qL).hom ≫
        Functor.whiskerLeft p₁ (pushPullTransform adj adj' η₂.hom) ≫
        (Functor.associator p₁ q'L p'₂).inv ≫
        Functor.whiskerRight (pushPullTransform adj' adj'' η₁.hom) p'₂ ≫
        (Functor.associator q''L p'₁ p'₂).hom := by
    ext X
    apply (adj.homEquiv ((p₁ ⋙ p₂).obj X) ((p'₁ ⋙ p'₂).obj (q''L.obj X))).injective
    rw [adj_homEquiv_pushPullTransform]
    simp only [NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.comp_id,
      Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
      Functor.comp_map]
    rw [Adjunction.homEquiv_naturality_right]
    change _ = (adj.homEquiv (p₂.obj (p₁.obj X)) (p'₂.obj (q'L.obj (p₁.obj X)))
      ((pushPullTransform adj adj' η₂.hom).app (p₁.obj X))) ≫
      q.map (p'₂.map ((pushPullTransform adj' adj'' η₁.hom).app X))
    rw [adj_homEquiv_pushPullTransform]
    simp only [Category.assoc]
    have hnat := η₂.hom.naturality ((pushPullTransform adj' adj'' η₁.hom).app X)
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
    rw [← hnat]
    rw [← Category.assoc, ← p₂.map_comp]
    have hMate₁ : adj'.unit.app (p₁.obj X) ≫ q'.map ((pushPullTransform adj' adj'' η₁.hom).app X) =
        p₁.map (adj''.unit.app X) ≫ η₁.hom.app (q''L.obj X) := by
      simpa only [Adjunction.homEquiv_unit] using adj_homEquiv_pushPullTransform adj' adj'' η₁.hom X
    rw [← Category.assoc (p₂.map (adj'.unit.app (p₁.obj X))), ← p₂.map_comp, hMate₁]
  rw [hComp]
  infer_instance

/-- Vertical pasting of left adjointable squares is left adjointable:
given squares `η₁ : q'₁ ⋙ p ≅ p' ⋙ q₁` and `η₂ : q'₂ ⋙ r ≅ p ⋙ q₂`
(with `q'₁ : C' ⥤ D'`, `q'₂ : D' ⥤ E'`, `q₁ : C ⥤ D`, `q₂ : D ⥤ E`, and
`p' : C' ⥤ C`, `p : D' ⥤ D`, `r : E' ⥤ E`),
their pasted square `(q'₁ ⋙ q'₂) ⋙ r ≅ p' ⋙ (q₁ ⋙ q₂)` is left adjointable. -/
theorem isLeftAdjointable_paste_vertical
    {E' : Type*} [Category E'] {E : Type*} [Category E]
    {p' : C' ⥤ C} {p : D' ⥤ D} {r : E' ⥤ E}
    {q'₁ : C' ⥤ D'} {q'₂ : D' ⥤ E'} {q₁ : C ⥤ D} {q₂ : D ⥤ E}
    (η₁ : q'₁ ⋙ p ≅ p' ⋙ q₁) (η₂ : q'₂ ⋙ r ≅ p ⋙ q₂)
    (h₁ : IsLeftAdjointable η₁) (h₂ : IsLeftAdjointable η₂) :
    IsLeftAdjointable
      (Functor.associator q'₁ q'₂ r ≪≫
        Functor.isoWhiskerLeft q'₁ η₂ ≪≫
        (Functor.associator q'₁ p q₂).symm ≪≫
        Functor.isoWhiskerRight η₁ q₂ ≪≫
        Functor.associator p' q₁ q₂) := by
  obtain ⟨q₁L, q'₁L, adj₁, adj'₁, hIso₁⟩ := h₁
  obtain ⟨q₂L, q'₂L, adj₂, adj'₂, hIso₂⟩ := h₂
  rw [isLeftAdjointable_iff_isIso_pushPullTransform (adj₂.comp adj₁) (adj'₂.comp adj'₁)]
  have hComp : pushPullTransform (adj₂.comp adj₁) (adj'₂.comp adj'₁)
      (Functor.associator q'₁ q'₂ r ≪≫
        Functor.isoWhiskerLeft q'₁ η₂ ≪≫
        (Functor.associator q'₁ p q₂).symm ≪≫
        Functor.isoWhiskerRight η₁ q₂ ≪≫
        Functor.associator p' q₁ q₂).hom =
      (Functor.associator r q₂L q₁L).inv ≫
        Functor.whiskerRight (pushPullTransform adj₂ adj'₂ η₂.hom) q₁L ≫
        (Functor.associator q'₂L p q₁L).hom ≫
        Functor.whiskerLeft q'₂L (pushPullTransform adj₁ adj'₁ η₁.hom) ≫
        (Functor.associator q'₂L q'₁L p').inv := by
    ext X
    apply ((adj₂.comp adj₁).homEquiv (r.obj X) (p'.obj ((q'₂L ⋙ q'₁L).obj X))).injective
    rw [adj_homEquiv_pushPullTransform]
    simp only [NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.comp_id,
      Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom]
    rw [Adjunction.comp_homEquiv]
    dsimp only [Equiv.trans_apply, Functor.comp_obj]
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    rw [adj_homEquiv_pushPullTransform, adj_homEquiv_pushPullTransform]
    simp only [Adjunction.comp_unit_app, Functor.map_comp, Category.assoc]
    have hnat := η₂.hom.naturality (adj'₁.unit.app (q'₂L.obj X))
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hnat
    rw [← Category.assoc (r.map (q'₂.map _)), hnat, Category.assoc]
  rw [hComp]
  infer_instance

end OrdinaryLeftAdjointable

/-! ### Section 2: Left Adjointable Squares of ∞-Categories (HTT Definition 7.3.1.2) -/

section QuasicategoryLeftAdjointable

universe u

/-- Natural transformation on homotopy categories induced by a simplicial homotopy
`H : SSet.Homotopy f g` between maps of simplicial sets `f g : A ⟶ B`. -/
noncomputable def homotopyNatTransOfHomotopy {A B : SSet.{u}} [B.Quasicategory] {f g : A ⟶ B}
    (H : SSet.Homotopy f g) :
    mapHomotopyCategory f ⟶ mapHomotopyCategory g :=
  SSet.Truncated.HomotopyCategory.mkNatTrans
    (fun x ↦ HomotopyCategory.homMk (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x))
    (by
      intro x y e
      let e' : A.Edge x y := Edge.mk e.edge e.src_eq e.tgt_eq
      change HomotopyCategory.homMk (e'.map f) ≫
          HomotopyCategory.homMk (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy y) =
        HomotopyCategory.homMk (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x) ≫
          HomotopyCategory.homMk (e'.map g)
      exact (HomotopyCategory.homMk_comp_homMk
          (Edge.CompStruct.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy e')).trans
        (HomotopyCategory.homMk_comp_homMk
          (Edge.CompStruct.ofSimplicialObjectHomotopy' H.toSimplicialObjectHomotopy e')).symm)

@[simp]
theorem homotopyNatTransOfHomotopy_app {A B : SSet.{u}} [B.Quasicategory] {f g : A ⟶ B}
    (H : SSet.Homotopy f g) (x : A _⦋0⦌) :
    (homotopyNatTransOfHomotopy H).app (HomotopyCategory.mk x) =
      HomotopyCategory.homMk (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x) := by
  rfl

/-- Postcompose a simplicial homotopy with a map of simplicial sets. -/
noncomputable def SSet.Homotopy.postcompose {X Y Z : SSet.{u}} {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) (k : Y ⟶ Z) : SSet.Homotopy (f ≫ k) (g ≫ k) where
  h := H.h ≫ k
  h₀ := by
    change ι₀ ≫ (H.h ≫ k) = f ≫ k
    rw [← Category.assoc, H.h₀]
  h₁ := by
    change ι₁ ≫ (H.h ≫ k) = g ≫ k
    rw [← Category.assoc, H.h₁]
  rel := by
    rw [← Category.assoc, H.rel]
    simp [Category.assoc]

/-- The natural transformation induced by a homotopy commutes with postcomposition. -/
theorem homotopyNatTransOfHomotopy_postcompose_app {X Y Z : SSet.{u}} [Y.Quasicategory]
    [Z.Quasicategory] {f g : X ⟶ Y} (H : SSet.Homotopy f g) (k : Y ⟶ Z)
    (x : X _⦋0⦌) :
    (homotopyNatTransOfHomotopy (SSet.Homotopy.postcompose H k)).app
        (HomotopyCategory.mk x) =
      (mapHomotopyCategory k).map ((homotopyNatTransOfHomotopy H).app (HomotopyCategory.mk x)) := by
  apply Arrow.mk_injective
  rfl

/-- Natural isomorphism on homotopy categories induced by a simplicial homotopy `H` whose
components at all vertices are equivalences in `B`. -/
noncomputable def homotopyNatIsoOfHomotopy {A B : SSet.{u}} [B.Quasicategory] {f g : A ⟶ B}
    (H : SSet.Homotopy f g)
    (hH : ∀ x : A _⦋0⦌,
      IsIso (HomotopyCategory.homMk
        (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x))) :
    mapHomotopyCategory f ≅ mapHomotopyCategory g := by
  have : ∀ x : A.HomotopyCategory, IsIso ((homotopyNatTransOfHomotopy H).app x) := by
    intro x
    induction x using HomotopyCategory.rec with
    | mk x => exact hH x
  have : IsIso (homotopyNatTransOfHomotopy H) := NatIso.isIso_of_isIso_app _
  exact asIso (homotopyNatTransOfHomotopy H)

@[simp]
theorem homotopyNatIsoOfHomotopy_app {A B : SSet.{u}} [B.Quasicategory] {f g : A ⟶ B}
    (H : SSet.Homotopy f g)
    (hH : ∀ x : A _⦋0⦌,
      IsIso (HomotopyCategory.homMk
        (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x)))
    (x : A _⦋0⦌) :
    ((homotopyNatIsoOfHomotopy H hH).app (HomotopyCategory.mk x)).hom =
      (homotopyNatTransOfHomotopy H).app (HomotopyCategory.mk x) := by
  rfl

/-- Postcomposition of a homotopy isomorphism acts componentwise on homotopy categories. -/
theorem homotopyNatIsoOfHomotopy_postcompose_app {X Y Z : SSet.{u}} [Y.Quasicategory]
    [Z.Quasicategory] {f g : X ⟶ Y} (H : SSet.Homotopy f g)
    (hH : ∀ x : X _⦋0⦌,
      IsIso (HomotopyCategory.homMk
        (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x)))
    (k : Y ⟶ Z)
    (hH' : ∀ x : X _⦋0⦌,
      IsIso (HomotopyCategory.homMk
        (Edge.ofSimplicialObjectHomotopy (SSet.Homotopy.postcompose H k).toSimplicialObjectHomotopy x)))
    (x : X _⦋0⦌) :
    ((homotopyNatIsoOfHomotopy (SSet.Homotopy.postcompose H k) hH').app
        (HomotopyCategory.mk x)).hom =
      (mapHomotopyCategory k).map
        ((homotopyNatIsoOfHomotopy H hH).app (HomotopyCategory.mk x)).hom := by
  rw [homotopyNatIsoOfHomotopy_app, homotopyNatIsoOfHomotopy_app,
    homotopyNatTransOfHomotopy_postcompose_app]

/-- **HTT Definition 7.3.1.2.** A diagram of ∞-categories (quasicategories)
```
C' --q'_*--> D'
|             |
p'_*          p_*
v             v
C  --q_*---> D
```
commuting up to a specified homotopy isomorphism
`η : mapHomotopyCategory q'_* ⋙ mapHomotopyCategory p_* ≅
  mapHomotopyCategory p'_* ⋙ mapHomotopyCategory q_*`
is *left adjointable* if the associated diagram of homotopy categories is left adjointable
in the sense of HTT Definition `7.3.1.1`. -/
@[expose]
def IsLeftAdjointableSquare {C' D' C D : SSet.{u}}
    {p' : C' ⟶ C} {q' : C' ⟶ D'} {p : D' ⟶ D} {q : C ⟶ D}
    (η : mapHomotopyCategory q' ⋙ mapHomotopyCategory p ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q) : Prop :=
  IsLeftAdjointable η

/-- **HTT Definition 7.3.1.2 (simplicial-homotopy form).** A diagram of quasicategories commuting
via a specified invertible simplicial homotopy `H : SSet.Homotopy (q'_* ≫ p_*) (p'_* ≫ q_*)` is
left adjointable if the induced diagram of homotopy categories is left adjointable. -/
@[expose]
noncomputable def IsLeftAdjointableHomotopySquare {C' D' C D : SSet.{u}} [D.Quasicategory]
    {p' : C' ⟶ C} {q' : C' ⟶ D'} {p : D' ⟶ D} {q : C ⟶ D}
    (H : SSet.Homotopy (q' ≫ p) (p' ≫ q))
    (hH : ∀ x : C' _⦋0⦌,
      IsIso (HomotopyCategory.homMk
        (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x))) : Prop :=
  IsLeftAdjointableSquare (p' := p') (q' := q') (p := p) (q := q)
    (eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp q' p)).symm ≪≫
      homotopyNatIsoOfHomotopy H hH ≪≫
      eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp p' q)))

end QuasicategoryLeftAdjointable

/-! ### Section 3: Cartesian / coCartesian Correspondence Criterion (HTT Remark 7.3.1.3) -/

section CorrespondenceCriterion

noncomputable section

universe u

/-! #### Fiber inclusions and strict interval correspondences -/

/-- The canonical interval correspondence on `f : M ⟶ Δ[1]` with endpoints its strict fibers
`D = correspondenceFiber f 0` and `C = correspondenceFiber f 1`. -/
@[expose]
def strictIntervalCorrespondence {M : SSet.{u}} (f : M ⟶ Δ[1]) :
    IntervalCorrespondence (correspondenceFiber f 0) (correspondenceFiber f 1) where
  total := M
  projection := f
  source := 𝟙 _
  target := 𝟙 _
  sourceEquivalence := SSet.categoricalEquivalences.of_isIso _
  targetEquivalence := SSet.categoricalEquivalences.of_isIso _

/-- Fiber restriction of a map `P : M' ⟶ M` over `Δ[1]` to the fiber over `i : Fin 2`. -/
def correspondenceFiberMap {M' M : SSet.{u}} (P : M' ⟶ M) (f : M ⟶ Δ[1]) (i : Fin 2) :
    correspondenceFiber (P ≫ f) i ⟶ correspondenceFiber f i :=
  pullback.lift (pullback.fst _ _ ≫ P) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])

@[reassoc (attr := simp)]
theorem correspondenceFiberMap_fst {M' M : SSet.{u}} (P : M' ⟶ M) (f : M ⟶ Δ[1]) (i : Fin 2) :
    correspondenceFiberMap P f i ≫ pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i)) =
      pullback.fst (P ≫ f) (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i)) ≫ P :=
  pullback.lift_fst _ _ _

/-- The strict fiber over `i : Fin 2` of an inner fibration `f : M ⟶ Δ[1]` is a quasicategory. -/
private theorem quasicategory_correspondenceFiber {M : SSet.{u}} (f : M ⟶ Δ[1])
    [InnerFibration f] (i : Fin 2) :
    (correspondenceFiber f i).Quasicategory :=
  quasicategory_of_innerFibration (pullback.snd f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i)))

private theorem fiber_incl_comp_proj {M : SSet.{u}} (f : M ⟶ Δ[1]) (i : Fin 2) :
    pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i)) ≫ f =
      SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  rw [pullback.condition, SSet.comp_const]

private theorem yonedaEquiv_symm_edge_map {X Y : SSet.{u}} (g : X ⟶ Y) {x y : X _⦋0⦌}
    (e : X.Edge x y) :
    SSet.yonedaEquiv.symm (e.map g).edge = SSet.yonedaEquiv.symm e.edge ≫ g := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

private theorem mapHomotopyCategory_comp_homMk {A B C : SSet.{u}} (g : A ⟶ B) (h : B ⟶ C)
    {x y : A _⦋0⦌} (e : A.Edge x y) :
    (mapHomotopyCategory h).map ((mapHomotopyCategory g).map (HomotopyCategory.homMk e)) =
      HomotopyCategory.homMk ((e.map g).map h) := by
  change (mapHomotopyCategory (g ≫ h)).map (HomotopyCategory.homMk e) = _
  exact mapHomotopyCategory_map_homMk (g ≫ h) e

private theorem mapHomotopyCategory_comp3_homMk {A B C D : SSet.{u}} (g : A ⟶ B) (h : B ⟶ C)
    (k : C ⟶ D) {x y : A _⦋0⦌} (e : A.Edge x y) :
    (mapHomotopyCategory k).map ((mapHomotopyCategory h).map ((mapHomotopyCategory g).map
      (HomotopyCategory.homMk e))) =
      HomotopyCategory.homMk (((e.map g).map h).map k) := by
  change (mapHomotopyCategory (g ≫ h ≫ k)).map (HomotopyCategory.homMk e) = _
  exact mapHomotopyCategory_map_homMk (g ≫ h ≫ k) e

private theorem edge_id_map_edge {X Y : SSet.{u}} (g : X ⟶ Y) (x : X _⦋0⦌) :
    (Edge.id (g.app (op ⦋0⦌) x)).edge = ((Edge.id x).map g).edge :=
  (ConcreteCategory.congr_hom (g.naturality (SimplexCategory.σ (0 : Fin 1)).op) x).symm

private theorem ofBijective_apply_symm {α β : Sort*} (f : α → β) (hf : Function.Bijective f)
    (b : β) : f ((Equiv.ofBijective f hf).symm b) = b :=
  (Equiv.ofBijective f hf).apply_symm_apply b

/-- For a quasicategory `X`, every morphism in `X.HomotopyCategory` is represented by an edge. -/
private theorem homMk_surjective {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (g : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    ∃ e : X.Edge x y, HomotopyCategory.homMk e = g := by
  suffices h : ∀ {a b : X.HomotopyCategory} (m : a ⟶ b),
      ∃ e : X.Edge (HomotopyCategory.objEquiv a) (HomotopyCategory.objEquiv b),
        HomotopyCategory.homMk e = m from h g
  intro a b m
  induction m using SSet.HomotopyCategory.hom_rec with
  | homMk e => exact ⟨e, rfl⟩
  | comp m₁ m₂ hm₁ hm₂ =>
    obtain ⟨e₁, rfl⟩ := hm₁
    obtain ⟨e₂, rfl⟩ := hm₂
    obtain ⟨⟨p, hp⟩⟩ := Truncated.Quasicategory₂.fill21 e₁.toTruncated e₂.toTruncated
    exact ⟨Edge.ofTruncated p,
      (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.ofTruncated hp)).symm⟩

private def edgeClassComparison (X : SSet.{u}) [X.Quasicategory] :
    X.HomotopyCategory ⥤ ((truncation 2).obj X).HomotopyCategory₂ :=
  Truncated.HomotopyCategory.lift Truncated.HomotopyCategory₂.mk
    (fun e ↦ Truncated.HomotopyCategory₂.homMk e)
    (fun _ ↦ Truncated.HomotopyCategory₂.homMk_id _)
    (fun h ↦ h.homotopyCategory₂_fac)

/-- For a quasicategory `X`, two edges with the same homotopy class are right-homotopic
(`Edge.CompStruct e (Edge.id y) e'`). -/
private theorem exists_compStruct_id_of_homMk_eq {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} {e e' : X.Edge x y}
    (h : HomotopyCategory.homMk e = HomotopyCategory.homMk e') :
    Nonempty (Edge.CompStruct e (Edge.id y) e') := by
  have hL : Truncated.HomotopicL e.toTruncated e'.toTruncated := by
    apply Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicL.mp
    have maps (p : X.Edge x y) :
        (edgeClassComparison X).map (HomotopyCategory.homMk p) =
          Truncated.HomotopyCategory₂.homMk p.toTruncated :=
      Truncated.HomotopyCategory.lift_map_homMk _ _ _ (fun t ↦ t.homotopyCategory₂_fac)
        p.toTruncated
    exact (maps e).symm.trans ((congrArg (edgeClassComparison X).map h).trans (maps e'))
  obtain ⟨t⟩ := hL
  exact ⟨Edge.CompStruct.ofTruncated t⟩

/-- For a quasicategory `X`, if `homMk u ≫ homMk v = homMk w` in `X.HomotopyCategory`, then there
exists a 2-simplex witnessing `Edge.CompStruct u v w` (via filling an inner 3-horn `Λ[3, 2]`). -/
private theorem exists_compStruct_of_homMk_comp_eq {X : SSet.{u}} [X.Quasicategory]
    {x y z : X _⦋0⦌} {u : X.Edge x y} {v : X.Edge y z} {w : X.Edge x z}
    (h : HomotopyCategory.homMk u ≫ HomotopyCategory.homMk v = HomotopyCategory.homMk w) :
    Nonempty (Edge.CompStruct u v w) := by
  obtain ⟨⟨w₀t, t₀t⟩⟩ := Truncated.Quasicategory₂.fill21 u.toTruncated v.toTruncated
  let w₀ : X.Edge x z := Edge.ofTruncated w₀t
  let t₀ : Edge.CompStruct u v w₀ := Edge.CompStruct.ofTruncated t₀t
  have hw₀ : HomotopyCategory.homMk w₀ = HomotopyCategory.homMk w :=
    (HomotopyCategory.homMk_comp_homMk t₀).symm.trans h
  obtain ⟨hR⟩ := exists_compStruct_id_of_homMk_eq hw₀
  -- Fill `Λ[3, 2]` with vertices `(x, y, z, z)` and faces `d₀ = compId v`, `d₁ = hR`, `d₃ = t₀`:
  let faces : ∀ j : Fin 4, j ≠ (2 : Fin 4) → ((Δ[2] : SSet.{u}) ⟶ X) :=
    fun j _ ↦ if j = 0 then SSet.yonedaEquiv.symm (Edge.CompStruct.compId v).simplex
      else if j = 1 then SSet.yonedaEquiv.symm hR.simplex
      else SSet.yonedaEquiv.symm t₀.simplex
  have hCompat : horn.IsCompatible faces := by
    intro a b ha hb hab
    fin_cases a <;> fin_cases b
    all_goals try contradiction
    · -- a = 0, b = 1: `δ 0 ≫ d₀ = δ 0 ≫ d₁` (`Edge.id z`)
      change stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm (Edge.CompStruct.compId v).simplex =
        stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm hR.simplex
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, (Edge.CompStruct.compId v).d₀, hR.d₀]
    · -- a = 0, b = 3: `δ 2 ≫ d₀ = δ 0 ≫ d₃` (`v`)
      change stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm (Edge.CompStruct.compId v).simplex =
        stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm t₀.simplex
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, (Edge.CompStruct.compId v).d₂, t₀.d₀]
    · -- a = 1, b = 3: `δ 2 ≫ d₁ = δ 1 ≫ d₃` (`w₀`)
      change stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm hR.simplex =
        stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm t₀.simplex
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, hR.d₂, t₀.d₁]
  obtain ⟨s, hs⟩ := SSet.Quasicategory.hornFilling (n := 3) (i := 2)
    (by decide) (by decide) hCompat.desc
  have hFace (j : Fin 4) (hj : j ≠ (2 : Fin 4)) : stdSimplex.δ j ≫ s = faces j hj := by
    rw [← horn.ι_ι (2 : Fin 4) j hj, Category.assoc, ← hs]
    exact hCompat.ι_desc j hj
  let σ₂ : (Δ[2] : SSet.{u}) ⟶ X := stdSimplex.δ (2 : Fin 4) ≫ s
  refine ⟨Edge.CompStruct.mk (SSet.yonedaEquiv σ₂) ?_ ?_ ?_⟩
  · have hSimp : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
        stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) := by
      apply SSet.yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [σ₂]
    rw [← Category.assoc, hSimp, Category.assoc, hFace 3 (by decide)]
    change SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm t₀.simplex) = u.edge
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact t₀.d₂
  · have hSimp : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
        stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) := by
      apply SSet.yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [σ₂]
    rw [← Category.assoc, hSimp, Category.assoc, hFace 0 (by decide)]
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫
      SSet.yonedaEquiv.symm (Edge.CompStruct.compId v).simplex) = v.edge
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact (Edge.CompStruct.compId v).d₁
  · have hSimp : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
        stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) := by
      apply SSet.yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [σ₂]
    rw [← Category.assoc, hSimp, Category.assoc, hFace 1 (by decide)]
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm hR.simplex) = w.edge
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact hR.d₁

/-- Any simplex `Δ[m] ⟶ Δ[1]` whose vertices all equal `i : Fin 2` is the constant map at `i`. -/
private theorem stdSimplex_to_one_eq_const {m : ℕ} (a : (Δ[m] : SSet.{u}) ⟶ Δ[1]) (i : Fin 2)
    (h : ∀ k : Fin (m + 1), SSet.yonedaEquiv a k = i) :
    a = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  apply SSet.yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun k ↦ ?_
  rw [h k]
  rfl

/-- Every edge `Δ[1] ⟶ Δ[1]` from `0` to `1` is `𝟙 Δ[1]`. -/
private theorem stdSimplex_one_eq_id_of_endpoints (a : (Δ[1] : SSet.{u}) ⟶ Δ[1])
    (h0 : SSet.yonedaEquiv a 0 = 0) (h1 : SSet.yonedaEquiv a 1 = 1) :
    a = 𝟙 (Δ[1] : SSet.{u}) := by
  apply SSet.yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun k ↦ ?_
  fin_cases k
  · exact h0
  · exact h1

/-- Every edge `e : x ⟶ y` in `M` whose endpoints lie in fiber `i` lifts uniquely to an edge in
`correspondenceFiber f i`. -/
private def liftFiberEdge {M : SSet.{u}} (f : M ⟶ Δ[1]) (i : Fin 2)
    {x y : (correspondenceFiber f i) _⦋0⦌}
    (e : M.Edge ((pullback.fst f _).app (op ⦋0⦌) x) ((pullback.fst f _).app (op ⦋0⦌) y)) :
    (correspondenceFiber f i).Edge x y := by
  let iF := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i))
  have hProj : SSet.yonedaEquiv.symm e.edge ≫ f = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
    apply stdSimplex_to_one_eq_const _ i
    intro k
    have hk (j : Fin 2) (v : (correspondenceFiber f i) _⦋0⦌)
        (hv : SSet.stdSimplex.δ j ≫ SSet.yonedaEquiv.symm e.edge = SSet.const (iF.app (op ⦋0⦌) v)) :
        SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge ≫ f) j.rev = i := by
      have hcomp : SSet.stdSimplex.δ j ≫ SSet.yonedaEquiv.symm e.edge ≫ f =
          SSet.const (stdSimplex.obj₀Equiv.symm i) := by
        rw [← Category.assoc, hv, ← SSet.const_comp (X := Δ[0]) v iF, Category.assoc,
          fiber_incl_comp_proj, SSet.comp_const]
      have hEv := congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv z)) hcomp
      rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp] at hEv
      fin_cases j
      · exact hEv
      · exact hEv
    fin_cases k
    · have h1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
          SSet.const (iF.app (op ⦋0⦌) x) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact e.src_eq
      exact hk 1 x h1
    · have h0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
          SSet.const (iF.app (op ⦋0⦌) y) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact e.tgt_eq
      exact hk 0 y h0
  let lifted : (Δ[1] : SSet.{u}) ⟶ correspondenceFiber f i :=
    pullback.lift (SSet.yonedaEquiv.symm e.edge) (stdSimplex.isTerminalObj₀.from _)
      (by rw [hProj, SSet.comp_const])
  refine Edge.mk (SSet.yonedaEquiv lifted) ?_ ?_
  · apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      exact e.src_eq
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      exact e.tgt_eq
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem liftFiberEdge_map {M : SSet.{u}} (f : M ⟶ Δ[1]) (i : Fin 2)
    {x y : (correspondenceFiber f i) _⦋0⦌}
    (e : M.Edge ((pullback.fst f _).app (op ⦋0⦌) x) ((pullback.fst f _).app (op ⦋0⦌) y)) :
    (liftFiberEdge f i e).map (pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i))) = e := by
  ext
  change ((pullback.fst f _).app (op ⦋1⦌)) (SSet.yonedaEquiv (pullback.lift _ _ _)) = e.edge
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-- Every 2-simplex in `M` with edges coming from fiber `i` lifts to a `CompStruct` in
`correspondenceFiber f i`. -/
private def liftFiberCompStruct {M : SSet.{u}} (f : M ⟶ Δ[1]) (i : Fin 2)
    {x y z : (correspondenceFiber f i) _⦋0⦌}
    {u : (correspondenceFiber f i).Edge x y} {v : (correspondenceFiber f i).Edge y z}
    {w : (correspondenceFiber f i).Edge x z}
    (t : Edge.CompStruct (u.map (pullback.fst f _)) (v.map (pullback.fst f _))
      (w.map (pullback.fst f _))) :
    Edge.CompStruct u v w := by
  let iF := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i))
  have hProj : SSet.yonedaEquiv.symm t.simplex ≫ f = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
    apply stdSimplex_to_one_eq_const _ i
    intro k
    have hδ (j : Fin 3) (e : (correspondenceFiber f i) _⦋1⦌)
        (hj : stdSimplex.δ j ≫ SSet.yonedaEquiv.symm t.simplex =
          SSet.yonedaEquiv.symm e ≫ iF) :
        stdSimplex.δ j ≫ SSet.yonedaEquiv.symm t.simplex ≫ f =
          SSet.const (stdSimplex.obj₀Equiv.symm i) := by
      rw [← Category.assoc, hj, Category.assoc, fiber_incl_comp_proj, SSet.comp_const]
    have hδ₂ : stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm t.simplex =
        SSet.yonedaEquiv.symm u.edge ≫ iF := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      exact t.d₂
    have hδ₀ : stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm t.simplex =
        SSet.yonedaEquiv.symm v.edge ≫ iF := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      exact t.d₀
    fin_cases k
    · have h := congrArg (fun q : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv q 0) (hδ 2 u.edge hδ₂)
      rw [stdSimplex.yonedaEquiv_δ_comp] at h
      exact h
    · have h := congrArg (fun q : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv q 1) (hδ 2 u.edge hδ₂)
      rw [stdSimplex.yonedaEquiv_δ_comp] at h
      exact h
    · have h := congrArg (fun q : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv q 1) (hδ 0 v.edge hδ₀)
      rw [stdSimplex.yonedaEquiv_δ_comp] at h
      exact h
  let lifted : (Δ[2] : SSet.{u}) ⟶ correspondenceFiber f i :=
    pullback.lift (SSet.yonedaEquiv.symm t.simplex) (stdSimplex.isTerminalObj₀.from _)
      (by rw [hProj, SSet.comp_const])
  have hface (j : Fin 3) (e : (correspondenceFiber f i) _⦋1⦌)
      (hj : M.δ j t.simplex = iF.app (op ⦋1⦌) e) :
      (correspondenceFiber f i).δ j (SSet.yonedaEquiv lifted) = e := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      exact hj
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact Edge.CompStruct.mk (SSet.yonedaEquiv lifted)
    (hface 2 u.edge t.d₂) (hface 0 v.edge t.d₀) (hface 1 w.edge t.d₁)

/-- For an inner fibration `f : M ⟶ Δ[1]`, the fiber inclusion `correspondenceFiber f i ⟶ M`
induces a **fully faithful** functor on homotopy categories. -/
private theorem correspondenceFiber_fullyFaithful {M : SSet.{u}} (f : M ⟶ Δ[1])
    [InnerFibration f] (i : Fin 2) :
    let : M.Quasicategory := quasicategory_of_innerFibration f
    let : (correspondenceFiber f i).Quasicategory := quasicategory_correspondenceFiber f i
    let iF := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i))
    (mapHomotopyCategory iF).Full ∧ (mapHomotopyCategory iF).Faithful := by
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let : (correspondenceFiber f i).Quasicategory := quasicategory_correspondenceFiber f i
  let iF := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i))
  constructor
  · exact
      { map_surjective := by
          intro x y g
          induction x using HomotopyCategory.rec with
          | mk x =>
            induction y using HomotopyCategory.rec with
            | mk y =>
              obtain ⟨e, rfl⟩ := homMk_surjective g
              refine ⟨HomotopyCategory.homMk (liftFiberEdge f i e), ?_⟩
              rw [mapHomotopyCategory_map_homMk]
              exact congrArg HomotopyCategory.homMk (liftFiberEdge_map f i e) }
  · exact
      { map_injective := by
          intro x y g₁ g₂ h
          induction x using HomotopyCategory.rec with
          | mk x =>
            induction y using HomotopyCategory.rec with
            | mk y =>
              obtain ⟨e₁, rfl⟩ := homMk_surjective g₁
              obtain ⟨e₂, rfl⟩ := homMk_surjective g₂
              rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at h
              obtain ⟨t⟩ := exists_compStruct_id_of_homMk_eq h
              have ht := liftFiberCompStruct f i (u := e₁) (v := Edge.id y) (w := e₂)
                (Edge.CompStruct.mk t.simplex t.d₂ (by simp [t.d₀]) t.d₁)
              have hcomp := HomotopyCategory.homMk_comp_homMk ht
              simpa only [HomotopyCategory.homMk_id, Category.comp_id] using hcomp }

/-- In particular, `mapHomotopyCategory (pullback.fst f _)` reflects isomorphisms. -/
private theorem isIso_fiber_iff_isIso_total {M : SSet.{u}} (f : M ⟶ Δ[1]) [InnerFibration f]
    (i : Fin 2) {x y : (correspondenceFiber f i).HomotopyCategory} (g : x ⟶ y) :
    IsIso g ↔
      IsIso ((mapHomotopyCategory (pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i)))).map g) := by
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let : (correspondenceFiber f i).Quasicategory := quasicategory_correspondenceFiber f i
  let iF := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i))
  obtain ⟨hFull, hFaith⟩ := correspondenceFiber_fullyFaithful f i
  constructor
  · intro _; infer_instance
  · intro _; exact isIso_of_fully_faithful (mapHomotopyCategory iF) g

/-- An edge `e : x ⟶ y` in `M` from fiber `0` to fiber `1` necessarily projects to `𝟙 Δ[1]`. -/
private theorem forwardEdge_proj_eq_id {M : SSet.{u}} (f : M ⟶ Δ[1])
    {x : (correspondenceFiber f 0) _⦋0⦌} {y : (correspondenceFiber f 1) _⦋0⦌}
    (e : M.Edge ((pullback.fst f _).app (op ⦋0⦌) x) ((pullback.fst f _).app (op ⦋0⦌) y)) :
    SSet.yonedaEquiv.symm e.edge ≫ f = 𝟙 (Δ[1] : SSet.{u}) := by
  let iD := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0))
  let iC := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))
  apply stdSimplex_one_eq_id_of_endpoints
  · have h1 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge ≫ f =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      rw [← Category.assoc]
      have hsrc : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
          SSet.const (iD.app (op ⦋0⦌) x) := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
        exact e.src_eq
      rw [hsrc, ← SSet.const_comp (X := Δ[0]) x iD, Category.assoc,
        fiber_incl_comp_proj, SSet.comp_const]
    have hEv := congrArg (fun q : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv q)) h1
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at hEv
    exact hEv
  · have h0 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge ≫ f =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      rw [← Category.assoc]
      have htgt : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
          SSet.const (iC.app (op ⦋0⦌) y) := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
        exact e.tgt_eq
      rw [htgt, ← SSet.const_comp (X := Δ[0]) y iC, Category.assoc,
        fiber_incl_comp_proj, SSet.comp_const]
    have hEv := congrArg (fun q : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv q)) h0
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at hEv
    exact hEv

/-! #### Universal property of Cartesian & coCartesian edges on homotopy categories -/

/-- Helper: map `Δ[2] ⟶ X` associated to a `CompStruct`. -/
private abbrev compStructMap {X : SSet.{u}} {x y z : X _⦋0⦌}
    {u : X.Edge x y} {v : X.Edge y z} {w : X.Edge x z}
    (t : Edge.CompStruct u v w) : (Δ[2] : SSet.{u}) ⟶ X :=
  SSet.yonedaEquiv.symm t.simplex

private theorem compStructMap_δ₂ {X : SSet.{u}} {x y z : X _⦋0⦌}
    {u : X.Edge x y} {v : X.Edge y z} {w : X.Edge x z} (t : Edge.CompStruct u v w) :
    stdSimplex.δ (2 : Fin 3) ≫ compStructMap t = SSet.yonedaEquiv.symm u.edge := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact t.d₂

private theorem compStructMap_δ₀ {X : SSet.{u}} {x y z : X _⦋0⦌}
    {u : X.Edge x y} {v : X.Edge y z} {w : X.Edge x z} (t : Edge.CompStruct u v w) :
    stdSimplex.δ (0 : Fin 3) ≫ compStructMap t = SSet.yonedaEquiv.symm v.edge := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact t.d₀

private theorem compStructMap_δ₁ {X : SSet.{u}} {x y z : X _⦋0⦌}
    {u : X.Edge x y} {v : X.Edge y z} {w : X.Edge x z} (t : Edge.CompStruct u v w) :
    stdSimplex.δ (1 : Fin 3) ≫ compStructMap t = SSet.yonedaEquiv.symm w.edge := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact t.d₁

/-- The simplex `Δ[3] ⟶ Δ[1]` sending `0, 1, 2 ↦ 0` and `3 ↦ 1`. -/
private def baseZeroZeroZeroOne : (Δ[3] : SSet.{u}) ⟶ Δ[1] :=
  stdSimplex.map (SimplexCategory.Hom.mk ⟨fun k : Fin 4 ↦ if k.val < 3 then 0 else 1, by
    intro a b hab
    change (if a.val < 3 then (0 : Fin 2) else 1) ≤ (if b.val < 3 then 0 else 1)
    split_ifs with ha hb
    · exact le_rfl
    · exact Fin.zero_le _
    · omega
    · exact le_rfl⟩)

/-- The simplex `Δ[3] ⟶ Δ[1]` sending `0 ↦ 0` and `1, 2, 3 ↦ 1`. -/
private def baseZeroOneOneOne : (Δ[3] : SSet.{u}) ⟶ Δ[1] :=
  stdSimplex.map (SimplexCategory.Hom.mk ⟨fun k : Fin 4 ↦ if k.val = 0 then 0 else 1, by
    intro a b hab
    change (if a.val = 0 then (0 : Fin 2) else 1) ≤ (if b.val = 0 then 0 else 1)
    split_ifs with ha hb
    · exact le_rfl
    · exact Fin.zero_le _
    · omega
    · exact le_rfl⟩)

/-- Any 2-simplex `Δ[2] ⟶ Δ[1]` whose `δ 0` edge is `𝟙 Δ[1]` and whose `δ 2` edge is `const 0`
equals `stdSimplex.σ 0`. -/
private theorem stdSimplex_two_eq_σ₀ (a : (Δ[2] : SSet.{u}) ⟶ Δ[1])
    (h2 : stdSimplex.δ (2 : Fin 3) ≫ a = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (h0 : stdSimplex.δ (0 : Fin 3) ≫ a = 𝟙 (Δ[1] : SSet.{u})) :
    a = stdSimplex.σ (0 : Fin 2) := by
  apply SSet.yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun k ↦ ?_
  have hv2 (j : Fin 2) :
      SSet.yonedaEquiv a ((SimplexCategory.δ (2 : Fin 3)).toOrderHom j) = 0 := by
    have hEv := congrArg (fun q : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv q j) h2
    rw [stdSimplex.yonedaEquiv_δ_comp] at hEv
    exact hEv
  have hv0 (j : Fin 2) :
      SSet.yonedaEquiv a ((SimplexCategory.δ (0 : Fin 3)).toOrderHom j) = j := by
    have hEv := congrArg (fun q : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv q j) h0
    rw [stdSimplex.yonedaEquiv_δ_comp] at hEv
    exact hEv
  fin_cases k
  · exact hv2 0
  · exact hv2 1
  · exact hv0 1

/-- Any 2-simplex `Δ[2] ⟶ Δ[1]` whose `δ 2` edge is `𝟙 Δ[1]` and whose `δ 0` edge is `const 1`
equals `stdSimplex.σ 1`. -/
private theorem stdSimplex_two_eq_σ₁ (a : (Δ[2] : SSet.{u}) ⟶ Δ[1])
    (h2 : stdSimplex.δ (2 : Fin 3) ≫ a = 𝟙 (Δ[1] : SSet.{u}))
    (h0 : stdSimplex.δ (0 : Fin 3) ≫ a = SSet.const (stdSimplex.obj₀Equiv.symm 1)) :
    a = stdSimplex.σ (1 : Fin 2) := by
  apply SSet.yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun k ↦ ?_
  have hv2 (j : Fin 2) :
      SSet.yonedaEquiv a ((SimplexCategory.δ (2 : Fin 3)).toOrderHom j) = j := by
    have hEv := congrArg (fun q : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv q j) h2
    rw [stdSimplex.yonedaEquiv_δ_comp] at hEv
    exact hEv
  have hv0 (j : Fin 2) :
      SSet.yonedaEquiv a ((SimplexCategory.δ (0 : Fin 3)).toOrderHom j) = 1 := by
    have hEv := congrArg (fun q : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv q j) h0
    rw [stdSimplex.yonedaEquiv_δ_comp] at hEv
    exact hEv
  fin_cases k
  · exact hv2 0
  · exact hv2 1
  · exact hv0 1

/-- **Universal property of an `f`-Cartesian edge on homotopy categories.**
If `e : iD(x) ⟶ iC(y)` is an `f`-Cartesian edge of `f : M ⟶ Δ[1]` over `𝟙 Δ[1]`, then for every
`z ∈ D`, postcomposition with `homMk e` is a bijection
`Hom_{hD}(z, x) ≃ Hom_{hM}(iD(z), iC(y))`. -/
private theorem bijective_postcomp_cartesianEdge {M : SSet.{u}} (f : M ⟶ Δ[1])
    [InnerFibration f] {x : (correspondenceFiber f 0) _⦋0⦌}
    {y : (correspondenceFiber f 1) _⦋0⦌}
    (e : M.Edge ((pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0))).app (op ⦋0⦌) x)
      ((pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))).app (op ⦋0⦌) y))
    (he : IsCartesianEdge f (SSet.yonedaEquiv.symm e.edge))
    (z : (correspondenceFiber f 0) _⦋0⦌) :
    Function.Bijective (fun α : HomotopyCategory.mk z ⟶ HomotopyCategory.mk x ↦
      (mapHomotopyCategory (pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0)))).map α ≫
        HomotopyCategory.homMk e) := by
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let : (correspondenceFiber f 0).Quasicategory := quasicategory_correspondenceFiber f 0
  let iD := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0))
  let iC := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))
  have heProj : SSet.yonedaEquiv.symm e.edge ≫ f = 𝟙 (Δ[1] : SSet.{u}) :=
    forwardEdge_proj_eq_id f e
  constructor
  · -- Injectivity via `Λ[3, 3]` lifting for the `f`-Cartesian edge `e`
    intro α₁ α₂ hEq
    obtain ⟨u, rfl⟩ := homMk_surjective α₁
    obtain ⟨v, rfl⟩ := homMk_surjective α₂
    dsimp only at hEq
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at hEq
    obtain ⟨w, hw⟩ := homMk_surjective
      (HomotopyCategory.homMk (u.map iD) ≫ HomotopyCategory.homMk e)
    obtain ⟨tu⟩ := exists_compStruct_of_homMk_comp_eq hw.symm
    obtain ⟨tv⟩ := exists_compStruct_of_homMk_comp_eq (hEq.symm.trans hw.symm)
    -- Build the `Λ[3, 3]` horn with faces `d₀ = tv`, `d₁ = tu`, `d₂ = idComp w`
    let faces : ∀ j : Fin 4, j ≠ Fin.last 3 → ((Δ[2] : SSet.{u}) ⟶ M) :=
      fun j _ ↦ if j = 0 then compStructMap tv
        else if j = 1 then compStructMap tu
        else compStructMap (Edge.CompStruct.idComp w)
    have hCompat : horn.IsCompatible faces := by
      intro a b ha hb hab
      fin_cases a <;> fin_cases b
      all_goals try contradiction
      · -- a = 0, b = 1: `δ 0 ≫ d₀ = δ 0 ≫ d₁` (`e = e`)
        change stdSimplex.δ (0 : Fin 3) ≫ compStructMap tv =
          stdSimplex.δ (0 : Fin 3) ≫ compStructMap tu
        rw [compStructMap_δ₀, compStructMap_δ₀]
      · -- a = 0, b = 2: `δ 1 ≫ d₀ = δ 0 ≫ d₂` (`w = w`)
        change stdSimplex.δ (1 : Fin 3) ≫ compStructMap tv =
          stdSimplex.δ (0 : Fin 3) ≫ compStructMap (Edge.CompStruct.idComp w)
        rw [compStructMap_δ₁, compStructMap_δ₀]
      · -- a = 1, b = 2: `δ 1 ≫ d₁ = δ 1 ≫ d₂` (`w = w`)
        change stdSimplex.δ (1 : Fin 3) ≫ compStructMap tu =
          stdSimplex.δ (1 : Fin 3) ≫ compStructMap (Edge.CompStruct.idComp w)
        rw [compStructMap_δ₁, compStructMap_δ₁]
    let d : (Λ[3, Fin.last 3] : SSet.{u}) ⟶ M := hCompat.desc
    have hProjFace (j : Fin 4) (hj : j ≠ Fin.last 3) :
        faces j hj ≫ f = stdSimplex.δ j ≫ baseZeroZeroZeroOne := by
      have hBase (k : Fin 4) (hk : k ≠ Fin.last 3) :
          stdSimplex.δ k ≫ baseZeroZeroZeroOne = stdSimplex.σ (0 : Fin 2) := by
        apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun t ↦ ?_
        fin_cases k <;> fin_cases t <;> first | contradiction | rfl
      rw [hBase j hj]
      fin_cases j
      · change compStructMap tv ≫ f = _
        apply stdSimplex_two_eq_σ₀
        · rw [← Category.assoc, compStructMap_δ₂, yonedaEquiv_symm_edge_map,
            Category.assoc, fiber_incl_comp_proj, SSet.comp_const]
        · rw [← Category.assoc, compStructMap_δ₀]; exact heProj
      · change compStructMap tu ≫ f = _
        apply stdSimplex_two_eq_σ₀
        · rw [← Category.assoc, compStructMap_δ₂, yonedaEquiv_symm_edge_map,
            Category.assoc, fiber_incl_comp_proj, SSet.comp_const]
        · rw [← Category.assoc, compStructMap_δ₀]; exact heProj
      · change compStructMap (Edge.CompStruct.idComp w) ≫ f = _
        apply stdSimplex_two_eq_σ₀
        · rw [← Category.assoc, compStructMap_δ₂]
          have hid : SSet.yonedaEquiv.symm (Edge.id (iD.app (op ⦋0⦌) z)).edge =
              SSet.yonedaEquiv.symm (Edge.id z).edge ≫ iD := by
            rw [edge_id_map_edge iD z, yonedaEquiv_symm_edge_map]
          rw [hid, Category.assoc, fiber_incl_comp_proj, SSet.comp_const]
        · rw [← Category.assoc, compStructMap_δ₀]
          exact forwardEdge_proj_eq_id f w
      · contradiction
    have hSq : CommSq d (horn 3 (Fin.last 3)).ι f baseZeroZeroZeroOne := ⟨by
      apply horn.hom_ext
      intro j hj
      rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
      congr 1
      rw [← Category.assoc, hCompat.ι_desc j hj, ← Category.assoc, horn.ι_ι, hProjFace j hj]⟩
    have hLast : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge 1 ≫ d =
        SSet.yonedaEquiv.symm e.edge := by
      have hFact : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} 1 =
          stdSimplex.δ (0 : Fin 3) ≫ horn.ι (Fin.last 3) 0 (by decide) := by
        apply (cancel_mono (horn 3 (Fin.last 3)).ι).1
        rw [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion,
          Category.assoc, horn.ι_ι]
        apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ ?_
        fin_cases k <;> rfl
      rw [hFact, Category.assoc, hCompat.ι_desc 0 (by decide)]
      exact compStructMap_δ₀ tv
    obtain ⟨L⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn f _).1 he 1 hSq hLast).exists_lift
    have hFace (j : Fin 4) (hj : j ≠ Fin.last 3) : stdSimplex.δ j ≫ L.l = faces j hj := by
      rw [← horn.ι_ι (Fin.last 3) j hj, Category.assoc, L.fac_left]
      exact hCompat.ι_desc j hj
    -- The missing face `δ 3 ≫ L.l` is a 2-simplex witnessing `CompStruct (Edge.id z) v u` in `D`!
    let σ₃ : (Δ[2] : SSet.{u}) ⟶ M := stdSimplex.δ (3 : Fin 4) ≫ L.l
    have hδ₂ : M.δ 2 (SSet.yonedaEquiv σ₃) = ((Edge.id z).map iD).edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hSimp : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) =
          stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) := by
        apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
      dsimp only [σ₃]
      rw [← Category.assoc, hSimp, Category.assoc, hFace 2 (by decide)]
      change SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ compStructMap (Edge.CompStruct.idComp w)) = _
      rw [compStructMap_δ₂, Equiv.apply_symm_apply]
      exact edge_id_map_edge iD z
    have hδ₀ : M.δ 0 (SSet.yonedaEquiv σ₃) = (v.map iD).edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hSimp : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) =
          stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) := by
        apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
      dsimp only [σ₃]
      rw [← Category.assoc, hSimp, Category.assoc, hFace 0 (by decide)]
      change SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ compStructMap tv) = _
      rw [compStructMap_δ₂, Equiv.apply_symm_apply]
    have hδ₁ : M.δ 1 (SSet.yonedaEquiv σ₃) = (u.map iD).edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hSimp : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) =
          stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) := by
        apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
      dsimp only [σ₃]
      rw [← Category.assoc, hSimp, Category.assoc, hFace 1 (by decide)]
      change SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ compStructMap tu) = _
      rw [compStructMap_δ₂, Equiv.apply_symm_apply]
    have hCompD : Edge.CompStruct (Edge.id z) v u :=
      liftFiberCompStruct f 0 (Edge.CompStruct.mk (SSet.yonedaEquiv σ₃) hδ₂ hδ₀ hδ₁)
    have hEqD := HomotopyCategory.homMk_comp_homMk hCompD
    simpa only [HomotopyCategory.homMk_id, Category.id_comp] using hEqD.symm
  · -- Surjectivity via `Λ[2, 2]` lifting for the `f`-Cartesian edge `e`
    intro g
    obtain ⟨w, rfl⟩ := homMk_surjective g
    have hwProj : SSet.yonedaEquiv.symm w.edge ≫ f = 𝟙 (Δ[1] : SSet.{u}) :=
      forwardEdge_proj_eq_id f w
    let faces : ∀ j : Fin 3, j ≠ Fin.last 2 → ((Δ[1] : SSet.{u}) ⟶ M) :=
      fun j _ ↦ if j = 0 then SSet.yonedaEquiv.symm e.edge else SSet.yonedaEquiv.symm w.edge
    have hCompat : horn.IsCompatible faces := by
      intro a b ha hb hab
      fin_cases a <;> fin_cases b
      all_goals try contradiction
      change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
        stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm w.edge
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, e.tgt_eq, w.tgt_eq]
    let d : (Λ[2, Fin.last 2] : SSet.{u}) ⟶ M := hCompat.desc
    have hSq : CommSq d (horn 2 (Fin.last 2)).ι f (stdSimplex.σ (0 : Fin 2)) := ⟨by
      apply horn.hom_ext
      intro j hj
      rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
      congr 1
      rw [← Category.assoc, hCompat.ι_desc j hj, ← Category.assoc, horn.ι_ι]
      fin_cases j
      · change SSet.yonedaEquiv.symm e.edge ≫ f = _
        rw [heProj]
        apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
      · change SSet.yonedaEquiv.symm w.edge ≫ f = _
        rw [hwProj]
        apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
      · contradiction⟩
    have hLast : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge 0 ≫ d =
        SSet.yonedaEquiv.symm e.edge := by
      have hFact : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} 0 =
          horn.ι (Fin.last 2) 0 (by decide) := by
        apply (cancel_mono (horn 2 (Fin.last 2)).ι).1
        rw [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion, horn.ι_ι]
        apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
      rw [hFact, hCompat.ι_desc 0 (by decide)]
      rfl
    obtain ⟨L⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn f _).1 he 0 hSq hLast).exists_lift
    have hFace (j : Fin 3) (hj : j ≠ Fin.last 2) : stdSimplex.δ j ≫ L.l = faces j hj := by
      rw [← horn.ι_ι (Fin.last 2) j hj, Category.assoc, L.fac_left]
      exact hCompat.ι_desc j hj
    let uEdgeM : M.Edge (iD.app (op ⦋0⦌) z) (iD.app (op ⦋0⦌) x) :=
      Edge.mk (M.δ 2 (SSet.yonedaEquiv L.l))
        (by
          have h1 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
              stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
            apply SSet.yonedaEquiv.injective
            refine stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl
          have hEv := congrArg (fun q : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦ SSet.yonedaEquiv (q ≫ L.l)) h1
          simp only [Category.assoc, hFace 1 (by decide), stdSimplex.yonedaEquiv_δ_comp] at hEv
          dsimp only [faces] at hEv
          rw [ite_eq_right (by decide), Equiv.apply_symm_apply] at hEv
          exact hEv.trans w.src_eq)
        (by
          have h0 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
              stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
            apply SSet.yonedaEquiv.injective
            refine stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl
          have hEv := congrArg (fun q : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦ SSet.yonedaEquiv (q ≫ L.l)) h0
          simp only [Category.assoc, hFace 0 (by decide), stdSimplex.yonedaEquiv_δ_comp] at hEv
          dsimp only [faces] at hEv
          rw [ite_eq_left rfl, Equiv.apply_symm_apply] at hEv
          exact hEv.trans e.src_eq)
    let u := liftFiberEdge f 0 uEdgeM
    refine ⟨HomotopyCategory.homMk u, ?_⟩
    dsimp only
    rw [mapHomotopyCategory_map_homMk, liftFiberEdge_map]
    refine HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (SSet.yonedaEquiv L.l) rfl ?_ ?_)
    · have h0 := congrArg SSet.yonedaEquiv (hFace 0 (by decide))
      rw [stdSimplex.yonedaEquiv_δ_comp] at h0
      exact h0.trans (Equiv.apply_symm_apply _ _)
    · have h1 := congrArg SSet.yonedaEquiv (hFace 1 (by decide))
      rw [stdSimplex.yonedaEquiv_δ_comp] at h1
      exact h1.trans (Equiv.apply_symm_apply _ _)

/-- **Dual universal property of an `f`-coCartesian edge on homotopy categories.**
If `e : iD(x) ⟶ iC(y)` is an `f`-coCartesian edge of `f : M ⟶ Δ[1]` over `𝟙 Δ[1]`, then for
every `w ∈ C`, precomposition with `homMk e` is a bijection
`Hom_{hC}(y, w) ≃ Hom_{hM}(iD(x), iC(w))`. -/
private theorem bijective_precomp_cocartesianEdge {M : SSet.{u}} (f : M ⟶ Δ[1])
    [InnerFibration f] {x : (correspondenceFiber f 0) _⦋0⦌}
    {y : (correspondenceFiber f 1) _⦋0⦌}
    (e : M.Edge ((pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0))).app (op ⦋0⦌) x)
      ((pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))).app (op ⦋0⦌) y))
    (he : IsCocartesianEdge f (SSet.yonedaEquiv.symm e.edge))
    (w : (correspondenceFiber f 1) _⦋0⦌) :
    Function.Bijective (fun β : HomotopyCategory.mk y ⟶ HomotopyCategory.mk w ↦
      HomotopyCategory.homMk e ≫
        (mapHomotopyCategory (pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1)))).map β) := by
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let : (correspondenceFiber f 1).Quasicategory := quasicategory_correspondenceFiber f 1
  let iC := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))
  have heProj : SSet.yonedaEquiv.symm e.edge ≫ f = 𝟙 (Δ[1] : SSet.{u}) :=
    forwardEdge_proj_eq_id f e
  constructor
  · -- Injectivity via `Λ[3, 0]` lifting for the `f`-coCartesian edge `e`
    intro β₁ β₂ hEq
    obtain ⟨u, rfl⟩ := homMk_surjective β₁
    obtain ⟨v, rfl⟩ := homMk_surjective β₂
    dsimp only at hEq
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at hEq
    obtain ⟨t, ht⟩ := homMk_surjective
      (HomotopyCategory.homMk e ≫ HomotopyCategory.homMk (u.map iC))
    obtain ⟨tu⟩ := exists_compStruct_of_homMk_comp_eq ht.symm
    obtain ⟨tv⟩ := exists_compStruct_of_homMk_comp_eq (hEq.symm.trans ht.symm)
    let faces : ∀ j : Fin 4, j ≠ 0 → ((Δ[2] : SSet.{u}) ⟶ M) :=
      fun j _ ↦ if j = 1 then compStructMap (Edge.CompStruct.compId t)
        else if j = 2 then compStructMap tu
        else compStructMap tv
    have hCompat : horn.IsCompatible faces := by
      intro a b ha hb hab
      fin_cases a <;> fin_cases b
      all_goals try contradiction
      · -- a = 1, b = 2: `δ 1 ≫ d₁ = δ 1 ≫ d₂` (`t = t`)
        change stdSimplex.δ (1 : Fin 3) ≫ compStructMap (Edge.CompStruct.compId t) =
          stdSimplex.δ (1 : Fin 3) ≫ compStructMap tu
        rw [compStructMap_δ₁, compStructMap_δ₁]
      · -- a = 1, b = 3: `δ 2 ≫ d₁ = δ 1 ≫ d₃` (`t = t`)
        change stdSimplex.δ (2 : Fin 3) ≫ compStructMap (Edge.CompStruct.compId t) =
          stdSimplex.δ (1 : Fin 3) ≫ compStructMap tv
        rw [compStructMap_δ₂, compStructMap_δ₁]
      · -- a = 2, b = 3: `δ 2 ≫ d₂ = δ 2 ≫ d₃` (`e = e`)
        change stdSimplex.δ (2 : Fin 3) ≫ compStructMap tu =
          stdSimplex.δ (2 : Fin 3) ≫ compStructMap tv
        rw [compStructMap_δ₂, compStructMap_δ₂]
    let d : (Λ[3, 0] : SSet.{u}) ⟶ M := hCompat.desc
    have hProjFace (j : Fin 4) (hj : j ≠ 0) :
        faces j hj ≫ f = stdSimplex.δ j ≫ baseZeroOneOneOne := by
      have hBase (k : Fin 4) (hk : k ≠ 0) :
          stdSimplex.δ k ≫ baseZeroOneOneOne = stdSimplex.σ (1 : Fin 2) := by
        apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun s ↦ ?_
        fin_cases k <;> fin_cases s <;> first | contradiction | rfl
      rw [hBase j hj]
      fin_cases j
      · contradiction
      · change compStructMap (Edge.CompStruct.compId t) ≫ f = _
        apply stdSimplex_two_eq_σ₁
        · rw [← Category.assoc, compStructMap_δ₂]
          exact forwardEdge_proj_eq_id f t
        · rw [← Category.assoc, compStructMap_δ₀]
          have hid : SSet.yonedaEquiv.symm (Edge.id (iC.app (op ⦋0⦌) w)).edge =
              SSet.yonedaEquiv.symm (Edge.id w).edge ≫ iC := by
            rw [edge_id_map_edge iC w, yonedaEquiv_symm_edge_map]
          rw [hid, Category.assoc, fiber_incl_comp_proj, SSet.comp_const]
      · change compStructMap tu ≫ f = _
        apply stdSimplex_two_eq_σ₁
        · rw [← Category.assoc, compStructMap_δ₂]; exact heProj
        · rw [← Category.assoc, compStructMap_δ₀, yonedaEquiv_symm_edge_map,
            Category.assoc, fiber_incl_comp_proj, SSet.comp_const]
      · change compStructMap tv ≫ f = _
        apply stdSimplex_two_eq_σ₁
        · rw [← Category.assoc, compStructMap_δ₂]; exact heProj
        · rw [← Category.assoc, compStructMap_δ₀, yonedaEquiv_symm_edge_map,
            Category.assoc, fiber_incl_comp_proj, SSet.comp_const]
    have hSq : CommSq d (horn 3 0).ι f baseZeroOneOneOne := ⟨by
      apply horn.hom_ext
      intro j hj
      rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
      congr 1
      rw [← Category.assoc, hCompat.ι_desc j hj, ← Category.assoc, horn.ι_ι, hProjFace j hj]⟩
    have hInit : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge 1 ≫ d =
        SSet.yonedaEquiv.symm e.edge := by
      have hFact : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 1 =
          stdSimplex.δ (2 : Fin 3) ≫ horn.ι (0 : Fin 4) 3 (by decide) := by
        apply (cancel_mono (horn 3 0).ι).1
        rw [LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι,
          Category.assoc, horn.ι_ι]
        apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
      rw [hFact, Category.assoc, hCompat.ι_desc 3 (by decide)]
      exact compStructMap_δ₂ tv
    obtain ⟨L⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn f _).1 he 1 hSq hInit).exists_lift
    have hFace (j : Fin 4) (hj : j ≠ 0) : stdSimplex.δ j ≫ L.l = faces j hj := by
      rw [← horn.ι_ι 0 j hj, Category.assoc, L.fac_left]
      exact hCompat.ι_desc j hj
    let σ₀ : (Δ[2] : SSet.{u}) ⟶ M := stdSimplex.δ (0 : Fin 4) ≫ L.l
    have hδ₂ : M.δ 2 (SSet.yonedaEquiv σ₀) = (v.map iC).edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hSimp : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) =
          stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) := by
        apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
      dsimp only [σ₀]
      rw [← Category.assoc, hSimp, Category.assoc, hFace 3 (by decide)]
      change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ compStructMap tv) = _
      rw [compStructMap_δ₀, Equiv.apply_symm_apply]
    have hδ₀ : M.δ 0 (SSet.yonedaEquiv σ₀) = ((Edge.id w).map iC).edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hSimp : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) =
          stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) := by
        apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
      dsimp only [σ₀]
      rw [← Category.assoc, hSimp, Category.assoc, hFace 1 (by decide)]
      change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ compStructMap (Edge.CompStruct.compId t)) = _
      rw [compStructMap_δ₀, Equiv.apply_symm_apply]
      exact edge_id_map_edge iC w
    have hδ₁ : M.δ 1 (SSet.yonedaEquiv σ₀) = (u.map iC).edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hSimp : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) =
          stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) := by
        apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
      dsimp only [σ₀]
      rw [← Category.assoc, hSimp, Category.assoc, hFace 2 (by decide)]
      change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ compStructMap tu) = _
      rw [compStructMap_δ₀, Equiv.apply_symm_apply]
    have hCompC : Edge.CompStruct v (Edge.id w) u :=
      liftFiberCompStruct f 1 (Edge.CompStruct.mk (SSet.yonedaEquiv σ₀) hδ₂ hδ₀ hδ₁)
    have hEqC := HomotopyCategory.homMk_comp_homMk hCompC
    simpa only [HomotopyCategory.homMk_id, Category.comp_id] using hEqC.symm
  · -- Surjectivity via `Λ[2, 0]` lifting for the `f`-coCartesian edge `e`
    intro g
    obtain ⟨t, rfl⟩ := homMk_surjective g
    have htProj : SSet.yonedaEquiv.symm t.edge ≫ f = 𝟙 (Δ[1] : SSet.{u}) :=
      forwardEdge_proj_eq_id f t
    let faces : ∀ j : Fin 3, j ≠ 0 → ((Δ[1] : SSet.{u}) ⟶ M) :=
      fun j _ ↦ if j = 1 then SSet.yonedaEquiv.symm t.edge else SSet.yonedaEquiv.symm e.edge
    have hCompat : horn.IsCompatible faces := by
      intro a b ha hb hab
      fin_cases a <;> fin_cases b
      all_goals try contradiction
      change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm t.edge =
        stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, t.src_eq, e.src_eq]
    let d : (Λ[2, 0] : SSet.{u}) ⟶ M := hCompat.desc
    have hSq : CommSq d (horn 2 0).ι f (stdSimplex.σ (1 : Fin 2)) := ⟨by
      apply horn.hom_ext
      intro j hj
      rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
      congr 1
      rw [← Category.assoc, hCompat.ι_desc j hj, ← Category.assoc, horn.ι_ι]
      fin_cases j
      · contradiction
      · change SSet.yonedaEquiv.symm t.edge ≫ f = _
        rw [htProj]
        apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
      · change SSet.yonedaEquiv.symm e.edge ≫ f = _
        rw [heProj]
        apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl⟩
    have hInit : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge 0 ≫ d =
        SSet.yonedaEquiv.symm e.edge := by
      have hFact : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 0 =
          horn.ι (0 : Fin 3) 2 (by decide) := by
        apply (cancel_mono (horn 2 0).ι).1
        rw [LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι, horn.ι_ι]
        apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
      rw [hFact, hCompat.ι_desc 2 (by decide)]
      rfl
    obtain ⟨L⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn f _).1 he 0 hSq hInit).exists_lift
    have hFace (j : Fin 3) (hj : j ≠ 0) : stdSimplex.δ j ≫ L.l = faces j hj := by
      rw [← horn.ι_ι 0 j hj, Category.assoc, L.fac_left]
      exact hCompat.ι_desc j hj
    let uEdgeM : M.Edge (iC.app (op ⦋0⦌) y) (iC.app (op ⦋0⦌) w) :=
      Edge.mk (M.δ 0 (SSet.yonedaEquiv L.l))
        (by
          have h1 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
              stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
            apply SSet.yonedaEquiv.injective
            refine stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl
          have hEv := congrArg (fun q : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦ SSet.yonedaEquiv (q ≫ L.l)) h1
          simp only [Category.assoc, hFace 2 (by decide), stdSimplex.yonedaEquiv_δ_comp] at hEv
          dsimp only [faces] at hEv
          rw [ite_eq_right (by decide), Equiv.apply_symm_apply] at hEv
          exact hEv.trans e.tgt_eq)
        (by
          have h0 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
              stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
            apply SSet.yonedaEquiv.injective
            refine stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl
          have hEv := congrArg (fun q : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦ SSet.yonedaEquiv (q ≫ L.l)) h0
          simp only [Category.assoc, hFace 1 (by decide), stdSimplex.yonedaEquiv_δ_comp] at hEv
          dsimp only [faces] at hEv
          rw [ite_eq_left rfl, Equiv.apply_symm_apply] at hEv
          exact hEv.trans t.tgt_eq)
    let u := liftFiberEdge f 1 uEdgeM
    refine ⟨HomotopyCategory.homMk u, ?_⟩
    dsimp only
    rw [mapHomotopyCategory_map_homMk, liftFiberEdge_map]
    refine HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (SSet.yonedaEquiv L.l) ?_ rfl ?_)
    · have h2 := congrArg SSet.yonedaEquiv (hFace 2 (by decide))
      rw [stdSimplex.yonedaEquiv_δ_comp] at h2
      exact h2.trans (Equiv.apply_symm_apply _ _)
    · have h1 := congrArg SSet.yonedaEquiv (hFace 1 (by decide))
      rw [stdSimplex.yonedaEquiv_δ_comp] at h1
      exact h1.trans (Equiv.apply_symm_apply _ _)

/-! #### 2-out-of-3 for Cartesian and coCartesian edges over `Δ[1]` -/

/-- Any edge in `Δ[1]` whose underlying map is constant is an isomorphism in `(Δ[1]).HomotopyCategory`. -/
private theorem isIso_homMk_of_const_stdSimplex_one {a b : (Δ[1] : SSet.{u}) _⦋0⦌}
    (e : (Δ[1] : SSet.{u}).Edge a b) (i : Fin 2)
    (he : SSet.yonedaEquiv.symm e.edge = SSet.const (stdSimplex.obj₀Equiv.symm i)) :
    IsIso (HomotopyCategory.homMk e) := by
  have ha : a = stdSimplex.obj₀Equiv.symm i := by
    rw [← e.src_eq]
    have h1 := congrArg (fun q : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ q)) he
    simpa [stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const, SSet.yonedaEquiv_const] using h1
  have hb : b = stdSimplex.obj₀Equiv.symm i := by
    rw [← e.tgt_eq]
    have h0 := congrArg (fun q : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ q)) he
    simpa [stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const, SSet.yonedaEquiv_const] using h0
  subst ha; subst hb
  have hEq : e = Edge.id (stdSimplex.obj₀Equiv.symm i) := by
    apply Edge.ext
    have h := congrArg SSet.yonedaEquiv he
    rw [Equiv.apply_symm_apply] at h
    exact h
  rw [hEq, HomotopyCategory.homMk_id]
  infer_instance

/-- If `f : M ⟶ Δ[1]` is a coCartesian fibration, then `oppositeIntervalProjection f : M.op ⟶ Δ[1]`
is a Cartesian fibration. -/
private theorem isCartesianFibration_oppositeIntervalProjection {M : SSet.{u}} (f : M ⟶ Δ[1])
    (hf : IsCocartesianFibration f) :
    IsCartesianFibration (oppositeIntervalProjection f) := by
  have hCartOp : IsCartesianFibration (SSet.opFunctor.map f) :=
    (isCartesianFibration_iff_shared _).2
      ((LeanFormalizations.Quasicategories.cocartesianFibrations_iff_op_cartesianFibrations f).1
        ((isCocartesianFibration_iff_shared f).1 hf))
  exact isCartesianFibration_comp hCartOp (isCartesianFibration_of_isIso (stdSimplex.opIso.{u} ⦋1⦌).hom)

/-- An edge in a quasicategory `X` is an isomorphism in `X.HomotopyCategory` if and only if its
opposite edge `opEdge e` is an isomorphism in `X.op.HomotopyCategory`. -/
private theorem isIso_homMk_opEdge_iff {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    (e : X.Edge x y) :
    IsIso (HomotopyCategory.homMk (opEdge e)) ↔ IsIso (HomotopyCategory.homMk e) := by
  let : X.op.Quasicategory := quasicategory_op
  rw [isIso_homMk_iff_nonempty_invStruct, isIso_homMk_iff_nonempty_invStruct]
  constructor
  · rintro ⟨invData⟩
    let inverse : X.Edge y x := Edge.mk (SSet.opObjEquiv invData.inv.edge)
      (by simp [SSet.δ_opObjEquiv, invData.inv.tgt_eq])
      (by simp [SSet.δ_opObjEquiv, invData.inv.src_eq])
    have hi : opEdge inverse = invData.inv := Edge.ext (Equiv.symm_apply_apply _ _)
    exact ⟨⟨inverse, unopTriangle (by simpa only [hi, opEdge_id] using invData.invHomId),
      unopTriangle (by simpa only [hi, opEdge_id] using invData.homInvId)⟩⟩
  · rintro ⟨invData⟩
    exact ⟨⟨opEdge invData.inv,
      by simpa only [opEdge_id] using opTriangle invData.invHomId,
      by simpa only [opEdge_id] using opTriangle invData.homInvId⟩⟩

private theorem yonedaEquiv_symm_opEdge {X : SSet.{u}} {x y : X _⦋0⦌} (e : X.Edge x y) :
    SSet.yonedaEquiv.symm (opEdge e).edge =
      LeanFormalizations.Quasicategories.opEdgeMap (SSet.yonedaEquiv.symm e.edge) := by
  apply SSet.yonedaEquiv.injective
  dsimp only [LeanFormalizations.Quasicategories.opEdgeMap]
  rw [Equiv.apply_symm_apply, opEdge_edge,
    LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap, Equiv.apply_symm_apply]

/-- For a Cartesian fibration `f : M ⟶ Δ[1]`, if `e : iD(x) ⟶ iC(y)` is `f`-Cartesian and
`e' : iD(x') ⟶ iC(y)` satisfies `iD(α) ≫ homMk e = homMk e'` in `hM`, then `e'` is `f`-Cartesian
if and only if `α` is an isomorphism in `hD`. -/
private theorem isCartesianEdge_iff_isIso_factor {M : SSet.{u}} (f : M ⟶ Δ[1])
    (hf : IsCartesianFibration f)
    {x' x : (correspondenceFiber f 0) _⦋0⦌} {y : (correspondenceFiber f 1) _⦋0⦌}
    (e : M.Edge ((pullback.fst f _).app (op ⦋0⦌) x) ((pullback.fst f _).app (op ⦋0⦌) y))
    (e' : M.Edge ((pullback.fst f _).app (op ⦋0⦌) x') ((pullback.fst f _).app (op ⦋0⦌) y))
    (he : IsCartesianEdge f (SSet.yonedaEquiv.symm e.edge))
    (α : HomotopyCategory.mk x' ⟶ HomotopyCategory.mk x)
    (hFac :
      (mapHomotopyCategory (pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0)))).map α ≫
        HomotopyCategory.homMk e = HomotopyCategory.homMk e') :
    IsCartesianEdge f (SSet.yonedaEquiv.symm e'.edge) ↔ IsIso α := by
  let : InnerFibration f := hf.innerFibration
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let : (correspondenceFiber f 0).Quasicategory := quasicategory_correspondenceFiber f 0
  let iD := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨u, rfl⟩ := homMk_surjective α
  rw [mapHomotopyCategory_map_homMk] at hFac
  obtain ⟨t⟩ := exists_compStruct_of_homMk_comp_eq hFac
  have h2of3 : IsCartesianEdge f (SSet.yonedaEquiv.symm (u.map iD).edge) ↔
      IsCartesianEdge f (SSet.yonedaEquiv.symm e'.edge) := by
    have h := hf.isCartesianEdge_first_iff_long (compStructMap t) (by rwa [compStructMap_δ₀])
    rwa [compStructMap_δ₂, compStructMap_δ₁] at h
  rw [← h2of3, isIso_fiber_iff_isIso_total f 0, mapHomotopyCategory_map_homMk]
  have hProjConst : SSet.yonedaEquiv.symm ((u.map iD).map f).edge =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    rw [yonedaEquiv_symm_edge_map, yonedaEquiv_symm_edge_map, Category.assoc,
      fiber_incl_comp_proj, SSet.comp_const]
  have hBaseIso : IsIso (HomotopyCategory.homMk ((u.map iD).map f)) :=
    isIso_homMk_of_const_stdSimplex_one _ 0 hProjConst
  change IsCartesianEdge f (SSet.yonedaEquiv.symm (u.map iD).edge) ↔
    IsIso (HomotopyCategory.homMk (u.map iD))
  rw [isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map f (u.map iD),
    and_iff_left hBaseIso, isPCartesianEdge_iff_shared, isCartesianEdge_iff_shared]

/-- Dual 2-out-of-3 for a coCartesian fibration `f : M ⟶ Δ[1]`:
if `ψ : iD(x) ⟶ iC(y)` is `f`-coCartesian and `φ : iD(x) ⟶ iC(y')` satisfies
`homMk ψ ≫ iC(θ) = homMk φ` in `hM`, then `φ` is `f`-coCartesian if and only if `θ` is an
isomorphism in `hC`. -/
private theorem isCocartesianEdge_iff_isIso_factor {M : SSet.{u}} (f : M ⟶ Δ[1])
    [InnerFibration f] (hf : IsCocartesianFibration f)
    {x : (correspondenceFiber f 0) _⦋0⦌} {y y' : (correspondenceFiber f 1) _⦋0⦌}
    (ψ : M.Edge ((pullback.fst f _).app (op ⦋0⦌) x) ((pullback.fst f _).app (op ⦋0⦌) y))
    (φ : M.Edge ((pullback.fst f _).app (op ⦋0⦌) x) ((pullback.fst f _).app (op ⦋0⦌) y'))
    (hψ : IsCocartesianEdge f (SSet.yonedaEquiv.symm ψ.edge))
    (θ : HomotopyCategory.mk y ⟶ HomotopyCategory.mk y')
    (hFac :
      HomotopyCategory.homMk ψ ≫
        (mapHomotopyCategory (pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1)))).map θ =
        HomotopyCategory.homMk φ) :
    IsCocartesianEdge f (SSet.yonedaEquiv.symm φ.edge) ↔ IsIso θ := by
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let : (correspondenceFiber f 1).Quasicategory := quasicategory_correspondenceFiber f 1
  let iC := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))
  obtain ⟨u, rfl⟩ := homMk_surjective θ
  rw [mapHomotopyCategory_map_homMk] at hFac
  obtain ⟨t⟩ := exists_compStruct_of_homMk_comp_eq hFac
  let pOp := oppositeIntervalProjection f
  have hpOp : IsCartesianFibration pOp := isCartesianFibration_oppositeIntervalProjection f hf
  let σOp : (Δ[2] : SSet.{u}) ⟶ M.op :=
    (stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map (compStructMap t)
  have hFaceOp (j : Fin 3) :
      stdSimplex.δ j ≫ σOp =
        LeanFormalizations.Quasicategories.opEdgeMap (stdSimplex.δ j.rev ≫ compStructMap t) := by
    dsimp only [σOp, LeanFormalizations.Quasicategories.opEdgeMap]
    rw [← Category.assoc, Functor.map_comp, ← Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc]
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ ?_
    fin_cases j <;> fin_cases k <;> rfl
  have h0Op : stdSimplex.δ (0 : Fin 3) ≫ σOp =
      LeanFormalizations.Quasicategories.opEdgeMap (SSet.yonedaEquiv.symm ψ.edge) := by
    have h := hFaceOp 0
    change stdSimplex.δ (0 : Fin 3) ≫ σOp =
      LeanFormalizations.Quasicategories.opEdgeMap (stdSimplex.δ (2 : Fin 3) ≫ compStructMap t) at h
    rw [h, compStructMap_δ₂]
  have h1Op : stdSimplex.δ (1 : Fin 3) ≫ σOp =
      LeanFormalizations.Quasicategories.opEdgeMap (SSet.yonedaEquiv.symm φ.edge) := by
    have h := hFaceOp 1
    change stdSimplex.δ (1 : Fin 3) ≫ σOp =
      LeanFormalizations.Quasicategories.opEdgeMap (stdSimplex.δ (1 : Fin 3) ≫ compStructMap t) at h
    rw [h, compStructMap_δ₁]
  have h2Op : stdSimplex.δ (2 : Fin 3) ≫ σOp =
      LeanFormalizations.Quasicategories.opEdgeMap (SSet.yonedaEquiv.symm (u.map iC).edge) := by
    have h := hFaceOp 2
    change stdSimplex.δ (2 : Fin 3) ≫ σOp =
      LeanFormalizations.Quasicategories.opEdgeMap (stdSimplex.δ (0 : Fin 3) ≫ compStructMap t) at h
    rw [h, compStructMap_δ₀]
  have h2of3 : IsCocartesianEdge f (SSet.yonedaEquiv.symm (u.map iC).edge) ↔
      IsCocartesianEdge f (SSet.yonedaEquiv.symm φ.edge) := by
    rw [isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalProjection f,
      isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalProjection f, ← h2Op, ← h1Op]
    exact hpOp.isCartesianEdge_first_iff_long σOp (by
      rw [h0Op]
      exact (isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalProjection f _).1 hψ)
  rw [← h2of3, isIso_fiber_iff_isIso_total f 1, mapHomotopyCategory_map_homMk]
  let : M.op.Quasicategory := quasicategory_op
  let : InnerFibration pOp := hpOp.innerFibration
  let uOp := opEdge (u.map iC)
  have huOpMap : SSet.yonedaEquiv.symm uOp.edge =
      LeanFormalizations.Quasicategories.opEdgeMap (SSet.yonedaEquiv.symm (u.map iC).edge) :=
    yonedaEquiv_symm_opEdge (u.map iC)
  have hProjOpConst : SSet.yonedaEquiv.symm (uOp.map pOp).edge =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    rw [yonedaEquiv_symm_edge_map, huOpMap]
    dsimp only [pOp, oppositeIntervalProjection, LeanFormalizations.Quasicategories.opEdgeMap]
    rw [Category.assoc, ← Category.assoc (SSet.opFunctor.map _), ← Functor.map_comp]
    have hProj1 : SSet.yonedaEquiv.symm (u.map iC).edge ≫ f =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      rw [yonedaEquiv_symm_edge_map, Category.assoc, fiber_incl_comp_proj, SSet.comp_const]
    rw [hProj1]
    apply stdSimplex_to_one_eq_const _ 0
    intro k
    fin_cases k <;> rfl
  have hBaseIso : IsIso (HomotopyCategory.homMk (uOp.map pOp)) :=
    isIso_homMk_of_const_stdSimplex_one _ 0 hProjOpConst
  change IsCocartesianEdge f (SSet.yonedaEquiv.symm (u.map iC).edge) ↔
    IsIso (HomotopyCategory.homMk (u.map iC))
  rw [isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalProjection f, ← huOpMap,
    isCartesianEdge_iff_shared, ← isPCartesianEdge_iff_shared,
    ← (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map pOp uOp).trans (and_iff_left hBaseIso)]
  exact isIso_homMk_opEdge_iff (u.map iC)

/-! #### Associated cylinder edges & homotopy-category adjunction -/

private def rightCylinderHomotopy {M : SSet.{u}} (f : M ⟶ Δ[1])
    {q : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    (G : (strictIntervalCorrespondence f).Cylinder
      (q ≫ (strictIntervalCorrespondence f).sourceInclusion)
      (strictIntervalCorrespondence f).targetInclusion) :
    SSet.Homotopy (q ≫ pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0)))
      (pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))) where
  h := G.hom
  h₀ := G.atSource.trans (by simp [strictIntervalCorrespondence, IntervalCorrespondence.sourceInclusion])
  h₁ := G.atTarget.trans (by simp [strictIntervalCorrespondence, IntervalCorrespondence.targetInclusion])
  rel := ((Subcomplex.isInitialBot (X := correspondenceFiber f 1)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

/-- The forward edge `iD(q_*(y)) ⟶ iC(y)` at `y ∈ C` of a right cylinder `G`. -/
def rightCylinderEdge {M : SSet.{u}} (f : M ⟶ Δ[1])
    {q : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    (G : (strictIntervalCorrespondence f).Cylinder
      (q ≫ (strictIntervalCorrespondence f).sourceInclusion)
      (strictIntervalCorrespondence f).targetInclusion)
    (y : (correspondenceFiber f 1) _⦋0⦌) :
    M.Edge
      ((pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0))).app (op ⦋0⦌) (q.app (op ⦋0⦌) y))
      ((pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))).app (op ⦋0⦌) y) :=
  Edge.ofSimplicialObjectHomotopy (rightCylinderHomotopy f G).toSimplicialObjectHomotopy y

private theorem rightCylinderEdge_yoneda {M : SSet.{u}} (f : M ⟶ Δ[1])
    {q : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    (G : (strictIntervalCorrespondence f).Cylinder
      (q ≫ (strictIntervalCorrespondence f).sourceInclusion)
      (strictIntervalCorrespondence f).targetInclusion)
    (y : (correspondenceFiber f 1) _⦋0⦌) :
    SSet.yonedaEquiv.symm (rightCylinderEdge f G y).edge =
      IntervalCorrespondence.intervalEdge y ≫ G.hom :=
  simplicialHomotopy_component_yoneda (rightCylinderHomotopy f G) y

private theorem rightCylinderEdge_naturality {M : SSet.{u}} (f : M ⟶ Δ[1]) [InnerFibration f]
    {q : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    (G : (strictIntervalCorrespondence f).Cylinder
      (q ≫ (strictIntervalCorrespondence f).sourceInclusion)
      (strictIntervalCorrespondence f).targetInclusion)
    {y₁ y₂ : (correspondenceFiber f 1) _⦋0⦌} (β : (correspondenceFiber f 1).Edge y₁ y₂) :
    (mapHomotopyCategory (pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0)))).map
        ((mapHomotopyCategory q).map (HomotopyCategory.homMk β)) ≫
        HomotopyCategory.homMk (rightCylinderEdge f G y₂) =
      HomotopyCategory.homMk (rightCylinderEdge f G y₁) ≫
        (mapHomotopyCategory (pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1)))).map
          (HomotopyCategory.homMk β) := by
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let H := rightCylinderHomotopy f G
  rw [mapHomotopyCategory_comp_homMk, mapHomotopyCategory_map_homMk]
  exact (HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy β)).trans
    (HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.ofSimplicialObjectHomotopy' H.toSimplicialObjectHomotopy β)).symm

private def leftCylinderHomotopy {M : SSet.{u}} (f : M ⟶ Δ[1])
    {qL : correspondenceFiber f 0 ⟶ correspondenceFiber f 1}
    (F : (strictIntervalCorrespondence f).Cylinder
      (strictIntervalCorrespondence f).sourceInclusion
      (qL ≫ (strictIntervalCorrespondence f).targetInclusion)) :
    SSet.Homotopy (pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0)))
      (qL ≫ pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))) where
  h := F.hom
  h₀ := F.atSource.trans (by simp [strictIntervalCorrespondence, IntervalCorrespondence.sourceInclusion])
  h₁ := F.atTarget.trans (by simp [strictIntervalCorrespondence, IntervalCorrespondence.targetInclusion])
  rel := ((Subcomplex.isInitialBot (X := correspondenceFiber f 0)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

/-- The forward edge `iD(x) ⟶ iC(q^*(x))` at `x ∈ D` of a left cylinder `F`. -/
def leftCylinderEdge {M : SSet.{u}} (f : M ⟶ Δ[1])
    {qL : correspondenceFiber f 0 ⟶ correspondenceFiber f 1}
    (F : (strictIntervalCorrespondence f).Cylinder
      (strictIntervalCorrespondence f).sourceInclusion
      (qL ≫ (strictIntervalCorrespondence f).targetInclusion))
    (x : (correspondenceFiber f 0) _⦋0⦌) :
    M.Edge
      ((pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0))).app (op ⦋0⦌) x)
      ((pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))).app (op ⦋0⦌) (qL.app (op ⦋0⦌) x)) :=
  Edge.ofSimplicialObjectHomotopy (leftCylinderHomotopy f F).toSimplicialObjectHomotopy x

private theorem leftCylinderEdge_yoneda {M : SSet.{u}} (f : M ⟶ Δ[1])
    {qL : correspondenceFiber f 0 ⟶ correspondenceFiber f 1}
    (F : (strictIntervalCorrespondence f).Cylinder
      (strictIntervalCorrespondence f).sourceInclusion
      (qL ≫ (strictIntervalCorrespondence f).targetInclusion))
    (x : (correspondenceFiber f 0) _⦋0⦌) :
    SSet.yonedaEquiv.symm (leftCylinderEdge f F x).edge =
      IntervalCorrespondence.intervalEdge x ≫ F.hom :=
  simplicialHomotopy_component_yoneda (leftCylinderHomotopy f F) x

private theorem leftCylinderEdge_naturality {M : SSet.{u}} (f : M ⟶ Δ[1]) [InnerFibration f]
    {qL : correspondenceFiber f 0 ⟶ correspondenceFiber f 1}
    (F : (strictIntervalCorrespondence f).Cylinder
      (strictIntervalCorrespondence f).sourceInclusion
      (qL ≫ (strictIntervalCorrespondence f).targetInclusion))
    {x₁ x₂ : (correspondenceFiber f 0) _⦋0⦌} (α : (correspondenceFiber f 0).Edge x₁ x₂) :
    (mapHomotopyCategory (pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0)))).map
        (HomotopyCategory.homMk α) ≫
        HomotopyCategory.homMk (leftCylinderEdge f F x₂) =
      HomotopyCategory.homMk (leftCylinderEdge f F x₁) ≫
        (mapHomotopyCategory (pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1)))).map
          ((mapHomotopyCategory qL).map (HomotopyCategory.homMk α)) := by
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let H := leftCylinderHomotopy f F
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_comp_homMk]
  exact (HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy α)).trans
    (HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.ofSimplicialObjectHomotopy' H.toSimplicialObjectHomotopy α)).symm

/-- Given an inner fibration `f : M ⟶ Δ[1]` with associated left functor `q^*`
and associated right functor `q_*`, construct the induced ordinary adjunction
`mapHomotopyCategory q^* ⊣ mapHomotopyCategory q_*` on homotopy categories directly from the
correspondence `M`. -/
def correspondenceHomotopyAdjunction {M : SSet.{u}} (f : M ⟶ Δ[1]) [InnerFibration f]
    {qL : correspondenceFiber f 0 ⟶ correspondenceFiber f 1}
    {q : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    (hqL : (strictIntervalCorrespondence f).IsAssociatedLeft qL)
    (hqR : (strictIntervalCorrespondence f).IsAssociatedRight q) :
    mapHomotopyCategory qL ⊣ mapHomotopyCategory q := by
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let : (correspondenceFiber f 0).Quasicategory := quasicategory_correspondenceFiber f 0
  let : (correspondenceFiber f 1).Quasicategory := quasicategory_correspondenceFiber f 1
  let iD := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0))
  let iC := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))
  let F := hqL.choose
  have hF : ∀ x, IsCocartesianEdge f (SSet.yonedaEquiv.symm (leftCylinderEdge f F x).edge) := fun x ↦ by
    rw [leftCylinderEdge_yoneda]; exact hqL.choose_spec x
  let G := hqR.choose
  have hG : ∀ y, IsCartesianEdge f (SSet.yonedaEquiv.symm (rightCylinderEdge f G y).edge) := fun y ↦ by
    rw [rightCylinderEdge_yoneda]; exact hqR.choose_spec y
  let eL (x : (correspondenceFiber f 0) _⦋0⦌) (y : (correspondenceFiber f 1) _⦋0⦌) :
      ((mapHomotopyCategory qL).obj (HomotopyCategory.mk x) ⟶ HomotopyCategory.mk y) ≃
        (HomotopyCategory.mk (iD.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk (iC.app (op ⦋0⦌) y)) :=
    Equiv.ofBijective _ (bijective_precomp_cocartesianEdge f (leftCylinderEdge f F x) (hF x) y)
  let eR (x : (correspondenceFiber f 0) _⦋0⦌) (y : (correspondenceFiber f 1) _⦋0⦌) :
      (HomotopyCategory.mk x ⟶ (mapHomotopyCategory q).obj (HomotopyCategory.mk y)) ≃
        (HomotopyCategory.mk (iD.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk (iC.app (op ⦋0⦌) y)) :=
    Equiv.ofBijective _ (bijective_postcomp_cartesianEdge f (rightCylinderEdge f G y) (hG y) x)
  let heq (X : (correspondenceFiber f 0).HomotopyCategory)
      (Y : (correspondenceFiber f 1).HomotopyCategory) :
      ((mapHomotopyCategory qL).obj X ⟶ Y) ≃ (X ⟶ (mapHomotopyCategory q).obj Y) :=
    (eL X.as.as Y.as.as).trans (eR X.as.as Y.as.as).symm
  have hChar (x : (correspondenceFiber f 0) _⦋0⦌) (y : (correspondenceFiber f 1) _⦋0⦌)
      (β : (mapHomotopyCategory qL).obj (HomotopyCategory.mk x) ⟶ HomotopyCategory.mk y) :
      (mapHomotopyCategory iD).map (heq (HomotopyCategory.mk x) (HomotopyCategory.mk y) β) ≫
          HomotopyCategory.homMk (rightCylinderEdge f G y) =
        HomotopyCategory.homMk (leftCylinderEdge f F x) ≫ (mapHomotopyCategory iC).map β :=
    (eR x y).apply_symm_apply (eL x y β)
  exact Adjunction.mkOfHomEquiv
    { homEquiv := heq
      homEquiv_naturality_left_symm := by
        intro X' X Y α g
        induction X' using HomotopyCategory.rec with
        | mk x' =>
          induction X using HomotopyCategory.rec with
          | mk x =>
            induction Y using HomotopyCategory.rec with
            | mk y =>
              apply (heq (HomotopyCategory.mk x') (HomotopyCategory.mk y)).injective
              rw [Equiv.apply_symm_apply]
              apply (bijective_postcomp_cartesianEdge f (rightCylinderEdge f G y) (hG y) x').1
              obtain ⟨αe, rfl⟩ := homMk_surjective α
              have hChar' := hChar x' y
                ((mapHomotopyCategory qL).map (HomotopyCategory.homMk αe) ≫
                  (heq (HomotopyCategory.mk x) (HomotopyCategory.mk y)).symm g)
              have hChar0 := hChar x y
                ((heq (HomotopyCategory.mk x) (HomotopyCategory.mk y)).symm g)
              rw [Equiv.apply_symm_apply] at hChar0
              have h1 : (mapHomotopyCategory iD).map (HomotopyCategory.homMk αe ≫ g) ≫
                  HomotopyCategory.homMk (rightCylinderEdge f G y) =
                  (mapHomotopyCategory iD).map (HomotopyCategory.homMk αe) ≫
                    ((mapHomotopyCategory iD).map g ≫ HomotopyCategory.homMk (rightCylinderEdge f G y)) :=
                (congrArg (· ≫ _) ((mapHomotopyCategory iD).map_comp _ _)).trans (Category.assoc _ _ _)
              have h2 : (mapHomotopyCategory iD).map (HomotopyCategory.homMk αe) ≫
                  ((mapHomotopyCategory iD).map g ≫ HomotopyCategory.homMk (rightCylinderEdge f G y)) =
                  ((mapHomotopyCategory iD).map (HomotopyCategory.homMk αe) ≫
                    HomotopyCategory.homMk (leftCylinderEdge f F x)) ≫
                    (mapHomotopyCategory iC).map ((heq (HomotopyCategory.mk x) (HomotopyCategory.mk y)).symm g) :=
                (congrArg (_ ≫ ·) hChar0).trans (Category.assoc _ _ _).symm
              have h3 : ((mapHomotopyCategory iD).map (HomotopyCategory.homMk αe) ≫
                  HomotopyCategory.homMk (leftCylinderEdge f F x)) ≫
                  (mapHomotopyCategory iC).map ((heq (HomotopyCategory.mk x) (HomotopyCategory.mk y)).symm g) =
                  HomotopyCategory.homMk (leftCylinderEdge f F x') ≫
                    (mapHomotopyCategory iC).map
                      ((mapHomotopyCategory qL).map (HomotopyCategory.homMk αe) ≫
                        (heq (HomotopyCategory.mk x) (HomotopyCategory.mk y)).symm g) :=
                (congrArg (· ≫ _) (leftCylinderEdge_naturality f F αe)).trans <|
                  (Category.assoc _ _ _).trans <|
                    congrArg (_ ≫ ·) ((mapHomotopyCategory iC).map_comp _ _).symm
              exact h1.trans (h2.trans (h3.trans hChar'.symm))
      homEquiv_naturality_right := by
        intro X Y Y' β₁ β₂
        induction X using HomotopyCategory.rec with
        | mk x =>
          induction Y using HomotopyCategory.rec with
          | mk y =>
            induction Y' using HomotopyCategory.rec with
            | mk y' =>
              apply (bijective_postcomp_cartesianEdge f (rightCylinderEdge f G y') (hG y') x).1
              obtain ⟨β₂e, rfl⟩ := homMk_surjective β₂
              have hChar' := hChar x y' (β₁ ≫ HomotopyCategory.homMk β₂e)
              have hChar0 := hChar x y β₁
              have h1 : HomotopyCategory.homMk (leftCylinderEdge f F x) ≫
                  (mapHomotopyCategory iC).map (β₁ ≫ HomotopyCategory.homMk β₂e) =
                  (HomotopyCategory.homMk (leftCylinderEdge f F x) ≫ (mapHomotopyCategory iC).map β₁) ≫
                    (mapHomotopyCategory iC).map (HomotopyCategory.homMk β₂e) :=
                (congrArg (HomotopyCategory.homMk (leftCylinderEdge f F x) ≫ ·)
                  ((mapHomotopyCategory iC).map_comp β₁ (HomotopyCategory.homMk β₂e))).trans
                  (Category.assoc _ _ _).symm
              have h2 : (HomotopyCategory.homMk (leftCylinderEdge f F x) ≫ (mapHomotopyCategory iC).map β₁) ≫
                  (mapHomotopyCategory iC).map (HomotopyCategory.homMk β₂e) =
                  (mapHomotopyCategory iD).map ((heq (HomotopyCategory.mk x) (HomotopyCategory.mk y)) β₁) ≫
                    (HomotopyCategory.homMk (rightCylinderEdge f G y) ≫
                      (mapHomotopyCategory iC).map (HomotopyCategory.homMk β₂e)) :=
                (congrArg (· ≫ _) hChar0.symm).trans (Category.assoc _ _ _)
              have h3 : (mapHomotopyCategory iD).map ((heq (HomotopyCategory.mk x) (HomotopyCategory.mk y)) β₁) ≫
                  (HomotopyCategory.homMk (rightCylinderEdge f G y) ≫
                    (mapHomotopyCategory iC).map (HomotopyCategory.homMk β₂e)) =
                  (mapHomotopyCategory iD).map
                    ((heq (HomotopyCategory.mk x) (HomotopyCategory.mk y)) β₁ ≫
                      (mapHomotopyCategory q).map (HomotopyCategory.homMk β₂e)) ≫
                    HomotopyCategory.homMk (rightCylinderEdge f G y') :=
                (congrArg (_ ≫ ·) (rightCylinderEdge_naturality f G β₂e).symm).trans <|
                  (Category.assoc _ _ _).symm.trans <|
                    congrArg (· ≫ _) ((mapHomotopyCategory iD).map_comp _ _).symm
              exact hChar'.trans (h1.trans (h2.trans h3)) }

/-- Key characterization of the unit and counit of `correspondenceHomotopyAdjunction` inside `hM`:
for any right cylinder `G` of `q_*` and left cylinder `F` of `q^*`,
1. `iD(unit_x) ≫ homMk(G_{q^*(x)}) = homMk(F_x)`
2. `homMk(F_{q_*(y)}) ≫ iC(counit_y) = homMk(G_y)`
(Here `F` and `G` are the chosen cylinders inside `correspondenceHomotopyAdjunction`.) -/
private theorem correspondenceHomotopyAdjunction_unit_and_counit {M : SSet.{u}} (f : M ⟶ Δ[1])
    [InnerFibration f]
    {qL : correspondenceFiber f 0 ⟶ correspondenceFiber f 1}
    {q : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    (hqL : (strictIntervalCorrespondence f).IsAssociatedLeft qL)
    (hqR : (strictIntervalCorrespondence f).IsAssociatedRight q) :
    let : M.Quasicategory := quasicategory_of_innerFibration f
    let : (correspondenceFiber f 0).Quasicategory := quasicategory_correspondenceFiber f 0
    let : (correspondenceFiber f 1).Quasicategory := quasicategory_correspondenceFiber f 1
    let iD := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0))
    let iC := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))
    let adj := correspondenceHomotopyAdjunction f hqL hqR
    (∀ x : (correspondenceFiber f 0) _⦋0⦌,
      (mapHomotopyCategory iD).map (adj.unit.app (HomotopyCategory.mk x)) ≫
          HomotopyCategory.homMk (rightCylinderEdge f hqR.choose (qL.app (op ⦋0⦌) x)) =
        HomotopyCategory.homMk (leftCylinderEdge f hqL.choose x)) ∧
    (∀ y : (correspondenceFiber f 1) _⦋0⦌,
      HomotopyCategory.homMk (leftCylinderEdge f hqL.choose (q.app (op ⦋0⦌) y)) ≫
          (mapHomotopyCategory iC).map (adj.counit.app (HomotopyCategory.mk y)) =
        HomotopyCategory.homMk (rightCylinderEdge f hqR.choose y)) := by
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let : (correspondenceFiber f 0).Quasicategory := quasicategory_correspondenceFiber f 0
  let : (correspondenceFiber f 1).Quasicategory := quasicategory_correspondenceFiber f 1
  let iD := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0))
  let iC := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))
  let F := hqL.choose
  have hF : ∀ x, IsCocartesianEdge f (SSet.yonedaEquiv.symm (leftCylinderEdge f F x).edge) := fun x ↦ by
    rw [leftCylinderEdge_yoneda]; exact hqL.choose_spec x
  let G := hqR.choose
  have hG : ∀ y, IsCartesianEdge f (SSet.yonedaEquiv.symm (rightCylinderEdge f G y).edge) := fun y ↦ by
    rw [rightCylinderEdge_yoneda]; exact hqR.choose_spec y
  constructor
  · intro x
    have h1 := ofBijective_apply_symm _
      (bijective_postcomp_cartesianEdge f (rightCylinderEdge f G (qL.app (op ⦋0⦌) x)) (hG _) x)
      (HomotopyCategory.homMk (leftCylinderEdge f F x) ≫
        (mapHomotopyCategory iC).map (𝟙 (HomotopyCategory.mk (qL.app (op ⦋0⦌) x))))
    have hId : HomotopyCategory.homMk (leftCylinderEdge f F x) ≫
        (mapHomotopyCategory iC).map (𝟙 (HomotopyCategory.mk (qL.app (op ⦋0⦌) x))) =
        HomotopyCategory.homMk (leftCylinderEdge f F x) :=
      (congrArg (HomotopyCategory.homMk (leftCylinderEdge f F x) ≫ ·)
        ((mapHomotopyCategory iC).map_id _)).trans (Category.comp_id _)
    exact h1.trans hId
  · intro y
    have h1 := ofBijective_apply_symm _
      (bijective_precomp_cocartesianEdge f (leftCylinderEdge f F (q.app (op ⦋0⦌) y)) (hF _) y)
      ((mapHomotopyCategory iD).map (𝟙 (HomotopyCategory.mk (q.app (op ⦋0⦌) y))) ≫
        HomotopyCategory.homMk (rightCylinderEdge f G y))
    have hId : (mapHomotopyCategory iD).map (𝟙 (HomotopyCategory.mk (q.app (op ⦋0⦌) y))) ≫
        HomotopyCategory.homMk (rightCylinderEdge f G y) =
        HomotopyCategory.homMk (rightCylinderEdge f G y) :=
      (congrArg (· ≫ _) ((mapHomotopyCategory iD).map_id _)).trans (Category.id_comp _)
    exact h1.trans hId

/-! #### HTT Remark 7.3.1.3: The induced transformation `α`, Cartesian preservation, and Left Adjointability -/

/-- **HTT Remark 7.3.1.3 (induced natural transformation `α`).**
Given `P : M' ⟶ M` and `f : M ⟶ Δ[1]` such that both `f` and `P ≫ f` are Cartesian fibrations,
and associated right functors `q_* : C ⟶ D` and `q'_* : C' ⟶ D'`, constructs the canonical natural
transformation
`α : mapHomotopyCategory q'_* ⋙ mapHomotopyCategory p_* ⟶
  mapHomotopyCategory p'_* ⋙ mapHomotopyCategory q_*`
characterized uniquely in `M.HomotopyCategory` at each `y' ∈ C'` by
`iD(α_{y'}) ≫ homMk(G_{p'_*(y')}) = homMk(P(G'_{y'}))`. -/
def correspondenceMate {M' M : SSet.{u}} (P : M' ⟶ M) (f : M ⟶ Δ[1])
    (hf : IsCartesianFibration f) (hf' : IsCartesianFibration (P ≫ f))
    {q : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    {q' : correspondenceFiber (P ≫ f) 1 ⟶ correspondenceFiber (P ≫ f) 0}
    (hqR : (strictIntervalCorrespondence f).IsAssociatedRight q)
    (hq'R : (strictIntervalCorrespondence (P ≫ f)).IsAssociatedRight q') :
    mapHomotopyCategory q' ⋙ mapHomotopyCategory (correspondenceFiberMap P f 0) ⟶
      mapHomotopyCategory (correspondenceFiberMap P f 1) ⋙ mapHomotopyCategory q := by
  let : InnerFibration f := hf.innerFibration
  let : InnerFibration (P ≫ f) := hf'.innerFibration
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let : M'.Quasicategory := quasicategory_of_innerFibration (P ≫ f)
  let : (correspondenceFiber f 0).Quasicategory := quasicategory_correspondenceFiber f 0
  let : (correspondenceFiber f 1).Quasicategory := quasicategory_correspondenceFiber f 1
  let : (correspondenceFiber (P ≫ f) 0).Quasicategory := quasicategory_correspondenceFiber (P ≫ f) 0
  let : (correspondenceFiber (P ≫ f) 1).Quasicategory := quasicategory_correspondenceFiber (P ≫ f) 1
  let iD := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0))
  let iC := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))
  let iD' := pullback.fst (P ≫ f) (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0))
  let iC' := pullback.fst (P ≫ f) (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))
  let p := correspondenceFiberMap P f 0
  let p' := correspondenceFiberMap P f 1
  let G := hqR.choose
  let G' := hq'R.choose
  have hG : ∀ y, IsCartesianEdge f (SSet.yonedaEquiv.symm (rightCylinderEdge f G y).edge) := fun y ↦ by
    rw [rightCylinderEdge_yoneda]; exact hqR.choose_spec y
  -- For `y' ∈ C'`, `P(G'_{y'})` has source `iD(p_*(q'_*(y')))` and target `iC(p'_*(y'))`:
  have hSrc (y' : (correspondenceFiber (P ≫ f) 1) _⦋0⦌) :
      P.app (op ⦋0⦌) (iD'.app (op ⦋0⦌) (q'.app (op ⦋0⦌) y')) =
        iD.app (op ⦋0⦌) (p.app (op ⦋0⦌) (q'.app (op ⦋0⦌) y')) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 0) (op ⦋0⦌)) _).symm
  have hTgt (y' : (correspondenceFiber (P ≫ f) 1) _⦋0⦌) :
      P.app (op ⦋0⦌) (iC'.app (op ⦋0⦌) y') = iC.app (op ⦋0⦌) (p'.app (op ⦋0⦌) y') :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 1) (op ⦋0⦌)) _).symm
  let PG' (y' : (correspondenceFiber (P ≫ f) 1) _⦋0⦌) :
      M.Edge (iD.app (op ⦋0⦌) (p.app (op ⦋0⦌) (q'.app (op ⦋0⦌) y')))
        (iC.app (op ⦋0⦌) (p'.app (op ⦋0⦌) y')) :=
    Edge.mk ((rightCylinderEdge (P ≫ f) G' y').map P).edge
      (((rightCylinderEdge (P ≫ f) G' y').map P).src_eq.trans (hSrc y'))
      (((rightCylinderEdge (P ≫ f) G' y').map P).tgt_eq.trans (hTgt y'))
  let eR (y' : (correspondenceFiber (P ≫ f) 1) _⦋0⦌) :=
    Equiv.ofBijective _ (bijective_postcomp_cartesianEdge f
      (rightCylinderEdge f G (p'.app (op ⦋0⦌) y')) (hG _) (p.app (op ⦋0⦌) (q'.app (op ⦋0⦌) y')))
  refine SSet.Truncated.HomotopyCategory.mkNatTrans
    (fun y' ↦ (eR y').symm (HomotopyCategory.homMk (PG' y'))) ?_
  intro y₁ y₂ β
  let βe : (correspondenceFiber (P ≫ f) 1).Edge y₁ y₂ := Edge.ofTruncated β
  apply (bijective_postcomp_cartesianEdge f
    (rightCylinderEdge f G (p'.app (op ⦋0⦌) y₂)) (hG _) (p.app (op ⦋0⦌) (q'.app (op ⦋0⦌) y₁))).1
  have hApp₂ := ofBijective_apply_symm _ (bijective_postcomp_cartesianEdge f
    (rightCylinderEdge f G (p'.app (op ⦋0⦌) y₂)) (hG _) (p.app (op ⦋0⦌) (q'.app (op ⦋0⦌) y₂)))
    (HomotopyCategory.homMk (PG' y₂))
  have hApp₁ := ofBijective_apply_symm _ (bijective_postcomp_cartesianEdge f
    (rightCylinderEdge f G (p'.app (op ⦋0⦌) y₁)) (hG _) (p.app (op ⦋0⦌) (q'.app (op ⦋0⦌) y₁)))
    (HomotopyCategory.homMk (PG' y₁))
  have hNatG : (mapHomotopyCategory iD).map ((mapHomotopyCategory q).map
        ((mapHomotopyCategory p').map (HomotopyCategory.homMk βe))) ≫
      HomotopyCategory.homMk (rightCylinderEdge f G (p'.app (op ⦋0⦌) y₂)) =
      HomotopyCategory.homMk (rightCylinderEdge f G (p'.app (op ⦋0⦌) y₁)) ≫
        (mapHomotopyCategory iC).map ((mapHomotopyCategory p').map (HomotopyCategory.homMk βe)) := by
    have h := rightCylinderEdge_naturality f G (βe.map p')
    rw [mapHomotopyCategory_comp_homMk, mapHomotopyCategory_map_homMk] at h
    rw [mapHomotopyCategory_comp3_homMk, mapHomotopyCategory_comp_homMk]
    exact h
  have h1 : (mapHomotopyCategory iD).map
        ((mapHomotopyCategory p).map ((mapHomotopyCategory q').map (HomotopyCategory.homMk βe))) ≫
      HomotopyCategory.homMk (PG' y₂) =
      HomotopyCategory.homMk (PG' y₁) ≫
        (mapHomotopyCategory iC).map ((mapHomotopyCategory p').map (HomotopyCategory.homMk βe)) := by
    rw [mapHomotopyCategory_comp3_homMk, mapHomotopyCategory_comp_homMk]
    let H' := rightCylinderHomotopy (P ≫ f) G'
    let HP : SSet.Homotopy (q' ≫ p ≫ iD) (p' ≫ iC) :=
      { h := H'.h ≫ P
        h₀ := (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ P) H'.h₀).trans <|
            (Category.assoc _ _ _).trans (congrArg (q' ≫ ·) (correspondenceFiberMap_fst P f 0).symm)
        h₁ := (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ P) H'.h₁).trans (correspondenceFiberMap_fst P f 1).symm
        rel := ((Subcomplex.isInitialBot (X := correspondenceFiber (P ≫ f) 1)).isInitialObj
          (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
    have hPG (y' : (correspondenceFiber (P ≫ f) 1) _⦋0⦌) :
        PG' y' = Edge.ofSimplicialObjectHomotopy HP.toSimplicialObjectHomotopy y' := by
      apply Edge.ext
      have h1 := simplicialHomotopy_component_yoneda H' y'
      have h2 := simplicialHomotopy_component_yoneda HP y'
      have h3 := congrArg (fun q ↦ SSet.yonedaEquiv (q ≫ P)) h1
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Category.assoc] at h3
      have h4 := congrArg SSet.yonedaEquiv h2
      rw [Equiv.apply_symm_apply] at h4
      exact h3.trans h4.symm
    rw [hPG y₂, hPG y₁]
    exact (HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.ofSimplicialObjectHomotopy HP.toSimplicialObjectHomotopy βe)).trans
      (HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.ofSimplicialObjectHomotopy' HP.toSimplicialObjectHomotopy βe)).symm
  have hL1 : (mapHomotopyCategory iD).map
      ((mapHomotopyCategory p).map ((mapHomotopyCategory q').map (HomotopyCategory.homMk βe)) ≫
        (eR y₂).symm (HomotopyCategory.homMk (PG' y₂))) ≫
      HomotopyCategory.homMk (rightCylinderEdge f G (p'.app (op ⦋0⦌) y₂)) =
      (mapHomotopyCategory iD).map
        ((mapHomotopyCategory p).map ((mapHomotopyCategory q').map (HomotopyCategory.homMk βe))) ≫
        HomotopyCategory.homMk (PG' y₂) :=
    (congrArg (· ≫ _) ((mapHomotopyCategory iD).map_comp _ _)).trans <|
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hApp₂)
  have hR1 : HomotopyCategory.homMk (PG' y₁) ≫
      (mapHomotopyCategory iC).map ((mapHomotopyCategory p').map (HomotopyCategory.homMk βe)) =
      (mapHomotopyCategory iD).map
        ((eR y₁).symm (HomotopyCategory.homMk (PG' y₁)) ≫
          (mapHomotopyCategory q).map ((mapHomotopyCategory p').map (HomotopyCategory.homMk βe))) ≫
        HomotopyCategory.homMk (rightCylinderEdge f G (p'.app (op ⦋0⦌) y₂)) :=
    (congrArg (· ≫ _) hApp₁.symm).trans <|
      (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) hNatG.symm).trans <|
          (Category.assoc _ _ _).symm.trans <|
            congrArg (· ≫ _) ((mapHomotopyCategory iD).map_comp _ _).symm
  exact hL1.trans (h1.trans hR1)

/-- Defining characterization of `correspondenceMate` in `M.HomotopyCategory`. -/
private theorem correspondenceMate_char {M' M : SSet.{u}} (P : M' ⟶ M) (f : M ⟶ Δ[1])
    (hf : IsCartesianFibration f) (hf' : IsCartesianFibration (P ≫ f))
    {q : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    {q' : correspondenceFiber (P ≫ f) 1 ⟶ correspondenceFiber (P ≫ f) 0}
    (hqR : (strictIntervalCorrespondence f).IsAssociatedRight q)
    (hq'R : (strictIntervalCorrespondence (P ≫ f)).IsAssociatedRight q')
    (y' : (correspondenceFiber (P ≫ f) 1) _⦋0⦌) :
    (mapHomotopyCategory (pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0)))).map
        ((correspondenceMate P f hf hf' hqR hq'R).app (HomotopyCategory.mk y')) ≫
      HomotopyCategory.homMk
        (rightCylinderEdge f hqR.choose ((correspondenceFiberMap P f 1).app (op ⦋0⦌) y')) =
      HomotopyCategory.homMk
        (Edge.mk ((rightCylinderEdge (P ≫ f) hq'R.choose y').map P).edge
          (((rightCylinderEdge (P ≫ f) hq'R.choose y').map P).src_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 0) (op ⦋0⦌)) _).symm)
          (((rightCylinderEdge (P ≫ f) hq'R.choose y').map P).tgt_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 1) (op ⦋0⦌)) _).symm)) := by
  let : InnerFibration f := hf.innerFibration
  let : M.Quasicategory := quasicategory_of_innerFibration f
  have hG : IsCartesianEdge f
      (SSet.yonedaEquiv.symm (rightCylinderEdge f hqR.choose ((correspondenceFiberMap P f 1).app (op ⦋0⦌) y')).edge) := by
    rw [rightCylinderEdge_yoneda]; exact hqR.choose_spec _
  unfold correspondenceMate
  exact ofBijective_apply_symm _ (bijective_postcomp_cartesianEdge f
    (rightCylinderEdge f hqR.choose ((correspondenceFiberMap P f 1).app (op ⦋0⦌) y')) hG
    ((correspondenceFiberMap P f 0).app (op ⦋0⦌) (q'.app (op ⦋0⦌) y')))
    (HomotopyCategory.homMk
      (Edge.mk ((rightCylinderEdge (P ≫ f) hq'R.choose y').map P).edge
        (((rightCylinderEdge (P ≫ f) hq'R.choose y').map P).src_eq.trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 0) (op ⦋0⦌)) _).symm)
        (((rightCylinderEdge (P ≫ f) hq'R.choose y').map P).tgt_eq.trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 1) (op ⦋0⦌)) _).symm)))

/-- **HTT Remark 7.3.1.3 (Part 1: Cartesian preservation criterion).**
Given `P : M' ⟶ M` and `f : M ⟶ Δ[1]` with both `f` and `P ≫ f` Cartesian fibrations,
the induced natural transformation `correspondenceMate P f hf hf' hqR hq'R` is an isomorphism
if and only if `P` carries every `(P ≫ f)`-Cartesian edge of `M'` to an `f`-Cartesian edge of `M`. -/
theorem isIso_correspondenceMate_iff_preservesCartesian {M' M : SSet.{u}} (P : M' ⟶ M)
    (f : M ⟶ Δ[1]) (hf : IsCartesianFibration f) (hf' : IsCartesianFibration (P ≫ f))
    {q : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    {q' : correspondenceFiber (P ≫ f) 1 ⟶ correspondenceFiber (P ≫ f) 0}
    (hqR : (strictIntervalCorrespondence f).IsAssociatedRight q)
    (hq'R : (strictIntervalCorrespondence (P ≫ f)).IsAssociatedRight q') :
    IsIso (correspondenceMate P f hf hf' hqR hq'R) ↔
      ∀ e : (Δ[1] : SSet.{u}) ⟶ M', IsCartesianEdge (P ≫ f) e → IsCartesianEdge f (e ≫ P) := by
  let : InnerFibration f := hf.innerFibration
  let : InnerFibration (P ≫ f) := hf'.innerFibration
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let : M'.Quasicategory := quasicategory_of_innerFibration (P ≫ f)
  let : (correspondenceFiber f 0).Quasicategory := quasicategory_correspondenceFiber f 0
  let : (correspondenceFiber (P ≫ f) 0).Quasicategory := quasicategory_correspondenceFiber (P ≫ f) 0
  let iD := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0))
  let iC := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))
  let iD' := pullback.fst (P ≫ f) (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0))
  let iC' := pullback.fst (P ≫ f) (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))
  let p := correspondenceFiberMap P f 0
  let p' := correspondenceFiberMap P f 1
  have hG : ∀ y, IsCartesianEdge f (SSet.yonedaEquiv.symm (rightCylinderEdge f hqR.choose y).edge) := fun y ↦ by
    rw [rightCylinderEdge_yoneda]; exact hqR.choose_spec y
  have hG' : ∀ y', IsCartesianEdge (P ≫ f) (SSet.yonedaEquiv.symm (rightCylinderEdge (P ≫ f) hq'R.choose y').edge) := fun y' ↦ by
    rw [rightCylinderEdge_yoneda]; exact hq'R.choose_spec y'
  have hAppIso (y' : (correspondenceFiber (P ≫ f) 1) _⦋0⦌) :
      IsIso ((correspondenceMate P f hf hf' hqR hq'R).app (HomotopyCategory.mk y')) ↔
        IsCartesianEdge f (SSet.yonedaEquiv.symm (rightCylinderEdge (P ≫ f) hq'R.choose y').edge ≫ P) := by
    let PG' : M.Edge (iD.app (op ⦋0⦌) (p.app (op ⦋0⦌) (q'.app (op ⦋0⦌) y')))
        (iC.app (op ⦋0⦌) (p'.app (op ⦋0⦌) y')) :=
      Edge.mk ((rightCylinderEdge (P ≫ f) hq'R.choose y').map P).edge
        (((rightCylinderEdge (P ≫ f) hq'R.choose y').map P).src_eq.trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 0) (op ⦋0⦌)) _).symm)
        (((rightCylinderEdge (P ≫ f) hq'R.choose y').map P).tgt_eq.trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 1) (op ⦋0⦌)) _).symm)
    have hEdgeEq : SSet.yonedaEquiv.symm PG'.edge =
        SSet.yonedaEquiv.symm (rightCylinderEdge (P ≫ f) hq'R.choose y').edge ≫ P := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    rw [← hEdgeEq]
    exact (isCartesianEdge_iff_isIso_factor f hf
      (rightCylinderEdge f hqR.choose (p'.app (op ⦋0⦌) y')) PG'
      (hG _) _ (correspondenceMate_char P f hf hf' hqR hq'R y')).symm
  constructor
  · intro hIso e he
    -- Case split on the base edge `e ≫ (P ≫ f) : Δ[1] ⟶ Δ[1]`:
    rcases stdSimplex_one_edge_cases (e ≫ P ≫ f) with hConst | hId
    · -- Degenerate base edge: `e` is an equivalence in `M'`, hence `e ≫ P` is an equivalence in `M`,
      -- hence `f`-Cartesian!
      let eEdge : M'.Edge _ _ := Edge.mk' (SSet.yonedaEquiv e)
      have heEq : SSet.yonedaEquiv.symm eEdge.edge = e := Equiv.symm_apply_apply _ _
      have hBaseConst : e ≫ P ≫ f = SSet.const (stdSimplex.obj₀Equiv.symm (SSet.yonedaEquiv (e ≫ P ≫ f) 0)) := by
        apply stdSimplex_to_one_eq_const _ _
        intro k; fin_cases k
        · rfl
        · exact hConst.symm
      have hBaseIso : IsIso (HomotopyCategory.homMk (eEdge.map (P ≫ f))) :=
        isIso_homMk_of_const_stdSimplex_one _ (SSet.yonedaEquiv (e ≫ P ≫ f) 0) (by
          rw [yonedaEquiv_symm_edge_map, heEq]
          exact hBaseConst)
      have : IsIso (HomotopyCategory.homMk eEdge) :=
        (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (P ≫ f) eEdge).2
          ⟨(isPCartesianEdge_iff_shared _ _).2 ((isCartesianEdge_iff_shared _ _).1 (heEq.symm ▸ he)),
           hBaseIso⟩
      have hPeIso : IsIso (HomotopyCategory.homMk (eEdge.map P)) := by
        have h : IsIso ((mapHomotopyCategory P).map (HomotopyCategory.homMk eEdge)) := inferInstance
        rwa [mapHomotopyCategory_map_homMk] at h
      have hPeCart := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map f (eEdge.map P)).1 hPeIso).1
      rw [isPCartesianEdge_iff_shared] at hPeCart
      have hPeEq : SSet.yonedaEquiv.symm (eEdge.map P).edge = e ≫ P := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl
      rw [← hPeEq, isCartesianEdge_iff_shared]
      exact hPeCart
    · -- Forward edge `e ≫ (P ≫ f) = 𝟙 Δ[1]`: lift endpoints to `x' ∈ D'`, `y' ∈ C'`!
      have hx' : stdSimplex.δ (1 : Fin 2) ≫ e ≫ P ≫ f = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        rw [hId, Category.comp_id, stdSimplex.δ_one_eq_const]
      have hy' : stdSimplex.δ (0 : Fin 2) ≫ e ≫ P ≫ f = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        rw [hId, Category.comp_id, stdSimplex.δ_zero_eq_const]
      let x' : (correspondenceFiber (P ≫ f) 0) _⦋0⦌ :=
        SSet.yonedaEquiv (pullback.lift (stdSimplex.δ (1 : Fin 2) ≫ e) (𝟙 Δ[0])
          (by rw [Category.assoc, hx', Category.id_comp]))
      let y' : (correspondenceFiber (P ≫ f) 1) _⦋0⦌ :=
        SSet.yonedaEquiv (pullback.lift (stdSimplex.δ (0 : Fin 2) ≫ e) (𝟙 Δ[0])
          (by rw [Category.assoc, hy', Category.id_comp]))
      have hx'Eq : iD'.app (op ⦋0⦌) x' = M'.δ 1 (SSet.yonedaEquiv e) := by
        dsimp only [x']
        rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, stdSimplex.yonedaEquiv_δ_comp]
      have hy'Eq : iC'.app (op ⦋0⦌) y' = M'.δ 0 (SSet.yonedaEquiv e) := by
        dsimp only [y']
        rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, stdSimplex.yonedaEquiv_δ_comp]
      let eEdge : M'.Edge (iD'.app (op ⦋0⦌) x') (iC'.app (op ⦋0⦌) y') :=
        Edge.mk (SSet.yonedaEquiv e) hx'Eq.symm hy'Eq.symm
      -- Compare `eEdge` with `rightCylinderEdge (P ≫ f) hq'R.choose y'` via a unique isomorphism `α` in `D'`:
      obtain ⟨α, hα⟩ := (bijective_postcomp_cartesianEdge (P ≫ f)
        (rightCylinderEdge (P ≫ f) hq'R.choose y') (hG' y') x').2 (HomotopyCategory.homMk eEdge)
      have : IsIso α := (isCartesianEdge_iff_isIso_factor (P ≫ f) hf'
        (rightCylinderEdge (P ≫ f) hq'R.choose y') eEdge (hG' y') α hα).1
        (by simpa [eEdge] using he)
      -- Map the factorization triangle along `P` into `M`:
      let eM : M.Edge (iD.app (op ⦋0⦌) (p.app (op ⦋0⦌) x')) (iC.app (op ⦋0⦌) (p'.app (op ⦋0⦌) y')) :=
        Edge.mk (eEdge.map P).edge
          ((eEdge.map P).src_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 0) (op ⦋0⦌)) _).symm)
          ((eEdge.map P).tgt_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 1) (op ⦋0⦌)) _).symm)
      let PG' : M.Edge (iD.app (op ⦋0⦌) (p.app (op ⦋0⦌) (q'.app (op ⦋0⦌) y')))
          (iC.app (op ⦋0⦌) (p'.app (op ⦋0⦌) y')) :=
        Edge.mk ((rightCylinderEdge (P ≫ f) hq'R.choose y').map P).edge
          (((rightCylinderEdge (P ≫ f) hq'R.choose y').map P).src_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 0) (op ⦋0⦌)) _).symm)
          (((rightCylinderEdge (P ≫ f) hq'R.choose y').map P).tgt_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 1) (op ⦋0⦌)) _).symm)
      have hPG'Cart : IsCartesianEdge f (SSet.yonedaEquiv.symm PG'.edge) := by
        have hEq : SSet.yonedaEquiv.symm PG'.edge =
            SSet.yonedaEquiv.symm (rightCylinderEdge (P ≫ f) hq'R.choose y').edge ≫ P := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
        rw [hEq]
        exact (hAppIso y').1 inferInstance
      obtain ⟨u, rfl⟩ := homMk_surjective α
      dsimp only at hα
      rw [mapHomotopyCategory_map_homMk] at hα
      obtain ⟨t⟩ := exists_compStruct_of_homMk_comp_eq hα
      have hFacM : (mapHomotopyCategory iD).map ((mapHomotopyCategory p).map (HomotopyCategory.homMk u)) ≫
          HomotopyCategory.homMk PG' = HomotopyCategory.homMk eM := by
        rw [mapHomotopyCategory_comp_homMk]
        refine HomotopyCategory.homMk_comp_homMk
          (Edge.CompStruct.mk (P.app (op ⦋2⦌) t.simplex) ?_ ?_ ?_)
        · change M.δ 2 (P.app (op ⦋2⦌) t.simplex) = ((u.map p).map iD).edge
          have hnat := ConcreteCategory.congr_hom (P.naturality (SimplexCategory.δ (2 : Fin 3)).op) t.simplex
          have hfst := ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 0) (op ⦋1⦌)) u.edge
          exact hnat.symm.trans ((congrArg (P.app (op ⦋1⦌)) t.d₂).trans hfst.symm)
        · change M.δ 0 (P.app (op ⦋2⦌) t.simplex) = PG'.edge
          have hnat := ConcreteCategory.congr_hom (P.naturality (SimplexCategory.δ (0 : Fin 3)).op) t.simplex
          exact hnat.symm.trans (congrArg (P.app (op ⦋1⦌)) t.d₀)
        · change M.δ 1 (P.app (op ⦋2⦌) t.simplex) = eM.edge
          have hnat := ConcreteCategory.congr_hom (P.naturality (SimplexCategory.δ (1 : Fin 3)).op) t.simplex
          exact hnat.symm.trans (congrArg (P.app (op ⦋1⦌)) t.d₁)
      have hpIso : IsIso ((mapHomotopyCategory p).map (HomotopyCategory.homMk u)) :=
        Functor.map_isIso (mapHomotopyCategory p) (HomotopyCategory.homMk u)
      have heMCart : IsCartesianEdge f (SSet.yonedaEquiv.symm eM.edge) :=
        (isCartesianEdge_iff_isIso_factor f hf PG' eM hPG'Cart
          ((mapHomotopyCategory p).map (HomotopyCategory.homMk u)) hFacM).2 hpIso
      have heMEq : SSet.yonedaEquiv.symm eM.edge = e ≫ P := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl
      rwa [← heMEq]
  · intro hPres
    have : ∀ Y' : (correspondenceFiber (P ≫ f) 1).HomotopyCategory,
        IsIso ((correspondenceMate P f hf hf' hqR hq'R).app Y') := by
      intro Y'
      induction Y' using HomotopyCategory.rec with
      | mk y' => exact (hAppIso y').2 (hPres _ (hG' y'))
    exact NatIso.isIso_of_isIso_app _

/-- When `P : M' ⟶ M` preserves Cartesian edges over `Δ[1]`, `correspondenceMate` is a natural
isomorphism `η : mapHomotopyCategory q'_* ⋙ mapHomotopyCategory p_* ≅
  mapHomotopyCategory p'_* ⋙ mapHomotopyCategory q_*`. -/
def correspondenceMateIso {M' M : SSet.{u}} (P : M' ⟶ M) (f : M ⟶ Δ[1])
    (hf : IsCartesianFibration f) (hf' : IsCartesianFibration (P ≫ f))
    {q : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    {q' : correspondenceFiber (P ≫ f) 1 ⟶ correspondenceFiber (P ≫ f) 0}
    (hqR : (strictIntervalCorrespondence f).IsAssociatedRight q)
    (hq'R : (strictIntervalCorrespondence (P ≫ f)).IsAssociatedRight q')
    (hPres : ∀ e : (Δ[1] : SSet.{u}) ⟶ M',
      IsCartesianEdge (P ≫ f) e → IsCartesianEdge f (e ≫ P)) :
    mapHomotopyCategory q' ⋙ mapHomotopyCategory (correspondenceFiberMap P f 0) ≅
      mapHomotopyCategory (correspondenceFiberMap P f 1) ⋙ mapHomotopyCategory q := by
  have : IsIso (correspondenceMate P f hf hf' hqR hq'R) :=
    (isIso_correspondenceMate_iff_preservesCartesian P f hf hf' hqR hq'R).2 hPres
  exact asIso (correspondenceMate P f hf hf' hqR hq'R)

/-- **HTT Remark 7.3.1.3 (triangle factorization of the push-pull transformation).**
When `P : M' ⟶ M` preserves Cartesian edges and both `f` and `P ≫ f` are also coCartesian
fibrations, at every vertex `D₀ ∈ D'`, the push-pull component
`γ_{D₀} : q^*(p_*(D₀)) ⟶ p'_*(q'^*(D₀))` satisfies the exact triangle equation
`homMk(ψ) ≫ iC(γ_{D₀}) = homMk(P(φ))` in `M.HomotopyCategory`, where `φ` is the `(P ≫ f)`-coCartesian
edge `F'_{D₀}` in `M'` and `ψ` is the `f`-coCartesian edge `F_{p_*(D₀)}` in `M`. -/
theorem correspondencePushPull_factorization {M' M : SSet.{u}} (P : M' ⟶ M) (f : M ⟶ Δ[1])
    (hfC : IsCartesianFibration f) (hf'C : IsCartesianFibration (P ≫ f))
    {qL : correspondenceFiber f 0 ⟶ correspondenceFiber f 1}
    {q : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    {q'L : correspondenceFiber (P ≫ f) 0 ⟶ correspondenceFiber (P ≫ f) 1}
    {q' : correspondenceFiber (P ≫ f) 1 ⟶ correspondenceFiber (P ≫ f) 0}
    (hqL : (strictIntervalCorrespondence f).IsAssociatedLeft qL)
    (hqR : (strictIntervalCorrespondence f).IsAssociatedRight q)
    (hq'L : (strictIntervalCorrespondence (P ≫ f)).IsAssociatedLeft q'L)
    (hq'R : (strictIntervalCorrespondence (P ≫ f)).IsAssociatedRight q')
    (hPres : ∀ e : (Δ[1] : SSet.{u}) ⟶ M',
      IsCartesianEdge (P ≫ f) e → IsCartesianEdge f (e ≫ P))
    (D₀ : (correspondenceFiber (P ≫ f) 0) _⦋0⦌) :
    let : InnerFibration f := hfC.innerFibration
    let : InnerFibration (P ≫ f) := hf'C.innerFibration
    let : M.Quasicategory := quasicategory_of_innerFibration f
    let iD := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0))
    let iC := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))
    let p := correspondenceFiberMap P f 0
    let p' := correspondenceFiberMap P f 1
    let adj := correspondenceHomotopyAdjunction f hqL hqR
    let adj' := correspondenceHomotopyAdjunction (P ≫ f) hq'L hq'R
    let η := correspondenceMateIso P f hfC hf'C hqR hq'R hPres
    let Pφ : M.Edge (iD.app (op ⦋0⦌) (p.app (op ⦋0⦌) D₀))
        (iC.app (op ⦋0⦌) (p'.app (op ⦋0⦌) (q'L.app (op ⦋0⦌) D₀))) :=
      Edge.mk ((leftCylinderEdge (P ≫ f) hq'L.choose D₀).map P).edge
        (((leftCylinderEdge (P ≫ f) hq'L.choose D₀).map P).src_eq.trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 0) (op ⦋0⦌)) _).symm)
        (((leftCylinderEdge (P ≫ f) hq'L.choose D₀).map P).tgt_eq.trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 1) (op ⦋0⦌)) _).symm)
    HomotopyCategory.homMk (leftCylinderEdge f hqL.choose (p.app (op ⦋0⦌) D₀)) ≫
      (mapHomotopyCategory iC).map ((pushPullTransform adj adj' η.hom).app (HomotopyCategory.mk D₀)) =
      HomotopyCategory.homMk Pφ := by
  let : InnerFibration f := hfC.innerFibration
  let : InnerFibration (P ≫ f) := hf'C.innerFibration
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let : M'.Quasicategory := quasicategory_of_innerFibration (P ≫ f)
  let : (correspondenceFiber f 0).Quasicategory := quasicategory_correspondenceFiber f 0
  let : (correspondenceFiber f 1).Quasicategory := quasicategory_correspondenceFiber f 1
  let : (correspondenceFiber (P ≫ f) 0).Quasicategory := quasicategory_correspondenceFiber (P ≫ f) 0
  let : (correspondenceFiber (P ≫ f) 1).Quasicategory := quasicategory_correspondenceFiber (P ≫ f) 1
  let iD := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0))
  let iC := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))
  let iD' := pullback.fst (P ≫ f) (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0))
  let p := correspondenceFiberMap P f 0
  let p' := correspondenceFiberMap P f 1
  let adj := correspondenceHomotopyAdjunction f hqL hqR
  let adj' := correspondenceHomotopyAdjunction (P ≫ f) hq'L hq'R
  let η := correspondenceMateIso P f hfC hf'C hqR hq'R hPres
  obtain ⟨hUnit, hCounit⟩ := correspondenceHomotopyAdjunction_unit_and_counit f hqL hqR
  obtain ⟨hUnit', _⟩ := correspondenceHomotopyAdjunction_unit_and_counit (P ≫ f) hq'L hq'R
  let u' : HomotopyCategory.mk D₀ ⟶ HomotopyCategory.mk (q'.app (op ⦋0⦌) (q'L.app (op ⦋0⦌) D₀)) :=
    adj'.unit.app (HomotopyCategory.mk D₀)
  let α : HomotopyCategory.mk (p.app (op ⦋0⦌) (q'.app (op ⦋0⦌) (q'L.app (op ⦋0⦌) D₀))) ⟶
      HomotopyCategory.mk (q.app (op ⦋0⦌) (p'.app (op ⦋0⦌) (q'L.app (op ⦋0⦌) D₀))) :=
    η.hom.app (HomotopyCategory.mk (q'L.app (op ⦋0⦌) D₀))
  let v : HomotopyCategory.mk (qL.app (op ⦋0⦌) (q.app (op ⦋0⦌) (p'.app (op ⦋0⦌) (q'L.app (op ⦋0⦌) D₀)))) ⟶
      HomotopyCategory.mk (p'.app (op ⦋0⦌) (q'L.app (op ⦋0⦌) D₀)) :=
    adj.counit.app (HomotopyCategory.mk (p'.app (op ⦋0⦌) (q'L.app (op ⦋0⦌) D₀)))
  let F := hqL.choose
  let G := hqR.choose
  let F' := hq'L.choose
  let G' := hq'R.choose
  -- Unfold `pushPullTransform` and apply naturality of `F`, counit identity, `η` char, and `unit'` identity!
  have hStep1 :
      (mapHomotopyCategory iC).map ((pushPullTransform adj adj' η.hom).app (HomotopyCategory.mk D₀)) =
        (mapHomotopyCategory iC).map ((mapHomotopyCategory qL).map ((mapHomotopyCategory p).map u' ≫ α)) ≫
          (mapHomotopyCategory iC).map v :=
    (congrArg (mapHomotopyCategory iC).map
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ v) ((mapHomotopyCategory qL).map_comp ((mapHomotopyCategory p).map u') α).symm))).trans
      ((mapHomotopyCategory iC).map_comp _ _)
  let uα : HomotopyCategory.mk (p.app (op ⦋0⦌) D₀) ⟶
      HomotopyCategory.mk (q.app (op ⦋0⦌) (p'.app (op ⦋0⦌) (q'L.app (op ⦋0⦌) D₀))) :=
    (mapHomotopyCategory p).map u' ≫ α
  obtain ⟨w, hw⟩ := homMk_surjective uα
  have hNatF : HomotopyCategory.homMk (leftCylinderEdge f F (p.app (op ⦋0⦌) D₀)) ≫
      (mapHomotopyCategory iC).map ((mapHomotopyCategory qL).map uα) =
      (mapHomotopyCategory iD).map uα ≫
        HomotopyCategory.homMk (leftCylinderEdge f F (q.app (op ⦋0⦌) (p'.app (op ⦋0⦌) (q'L.app (op ⦋0⦌) D₀)))) :=
    hw ▸ (leftCylinderEdge_naturality f F w).symm
  have hCounitE : HomotopyCategory.homMk
        (leftCylinderEdge f F (q.app (op ⦋0⦌) (p'.app (op ⦋0⦌) (q'L.app (op ⦋0⦌) D₀)))) ≫
      (mapHomotopyCategory iC).map v =
      HomotopyCategory.homMk (rightCylinderEdge f G (p'.app (op ⦋0⦌) (q'L.app (op ⦋0⦌) D₀))) :=
    hCounit (p'.app (op ⦋0⦌) (q'L.app (op ⦋0⦌) D₀))
  have hMateE := correspondenceMate_char P f hfC hf'C hqR hq'R (q'L.app (op ⦋0⦌) D₀)
  obtain ⟨u'e, hu'e⟩ := homMk_surjective u'
  have hUnit'E := hUnit' D₀
  change (mapHomotopyCategory iD').map u' ≫ _ = _ at hUnit'E
  rw [← hu'e, mapHomotopyCategory_map_homMk] at hUnit'E
  obtain ⟨t⟩ := exists_compStruct_of_homMk_comp_eq hUnit'E
  have hEnd : (mapHomotopyCategory iD).map ((mapHomotopyCategory p).map u') ≫
      HomotopyCategory.homMk
        (Edge.mk ((rightCylinderEdge (P ≫ f) G' (q'L.app (op ⦋0⦌) D₀)).map P).edge
          (((rightCylinderEdge (P ≫ f) G' (q'L.app (op ⦋0⦌) D₀)).map P).src_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 0) (op ⦋0⦌)) _).symm)
          (((rightCylinderEdge (P ≫ f) G' (q'L.app (op ⦋0⦌) D₀)).map P).tgt_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 1) (op ⦋0⦌)) _).symm)) =
      HomotopyCategory.homMk
        (Edge.mk ((leftCylinderEdge (P ≫ f) F' D₀).map P).edge
          (((leftCylinderEdge (P ≫ f) F' D₀).map P).src_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 0) (op ⦋0⦌)) _).symm)
          (((leftCylinderEdge (P ≫ f) F' D₀).map P).tgt_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 1) (op ⦋0⦌)) _).symm)) := by
    rw [← hu'e, mapHomotopyCategory_comp_homMk]
    refine HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (P.app (op ⦋2⦌) t.simplex) ?_ ?_ ?_)
    · change M.δ 2 (P.app (op ⦋2⦌) t.simplex) = ((u'e.map p).map iD).edge
      have hnat := ConcreteCategory.congr_hom (P.naturality (SimplexCategory.δ (2 : Fin 3)).op) t.simplex
      have hfst := ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 0) (op ⦋1⦌)) u'e.edge
      exact hnat.symm.trans ((congrArg (P.app (op ⦋1⦌)) t.d₂).trans hfst.symm)
    · have hnat := ConcreteCategory.congr_hom (P.naturality (SimplexCategory.δ (0 : Fin 3)).op) t.simplex
      exact hnat.symm.trans (congrArg (P.app (op ⦋1⦌)) t.d₀)
    · have hnat := ConcreteCategory.congr_hom (P.naturality (SimplexCategory.δ (1 : Fin 3)).op) t.simplex
      exact hnat.symm.trans (congrArg (P.app (op ⦋1⦌)) t.d₁)
  have hc1 : HomotopyCategory.homMk (leftCylinderEdge f F (p.app (op ⦋0⦌) D₀)) ≫
      (mapHomotopyCategory iC).map ((pushPullTransform adj adj' η.hom).app (HomotopyCategory.mk D₀)) =
      (HomotopyCategory.homMk (leftCylinderEdge f F (p.app (op ⦋0⦌) D₀)) ≫
        (mapHomotopyCategory iC).map ((mapHomotopyCategory qL).map uα)) ≫
        (mapHomotopyCategory iC).map v :=
    (congrArg (_ ≫ ·) hStep1).trans (Category.assoc _ _ _).symm
  have hc2 : (HomotopyCategory.homMk (leftCylinderEdge f F (p.app (op ⦋0⦌) D₀)) ≫
      (mapHomotopyCategory iC).map ((mapHomotopyCategory qL).map uα)) ≫
      (mapHomotopyCategory iC).map v =
      (mapHomotopyCategory iD).map uα ≫
        HomotopyCategory.homMk (rightCylinderEdge f G (p'.app (op ⦋0⦌) (q'L.app (op ⦋0⦌) D₀))) :=
    (congrArg (· ≫ _) hNatF).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hCounitE))
  have hc3 : (mapHomotopyCategory iD).map uα ≫
      HomotopyCategory.homMk (rightCylinderEdge f G (p'.app (op ⦋0⦌) (q'L.app (op ⦋0⦌) D₀))) =
      (mapHomotopyCategory iD).map ((mapHomotopyCategory p).map u') ≫
        ((mapHomotopyCategory iD).map α ≫
          HomotopyCategory.homMk (rightCylinderEdge f G (p'.app (op ⦋0⦌) (q'L.app (op ⦋0⦌) D₀)))) :=
    (congrArg (· ≫ _) ((mapHomotopyCategory iD).map_comp ((mapHomotopyCategory p).map u') α)).trans
      (Category.assoc _ _ _)
  exact hc1.trans (hc2.trans (hc3.trans ((congrArg (_ ≫ ·) hMateE).trans hEnd)))

/-- **HTT Remark 7.3.1.3 (Part 2: Left adjointability ⇔ preservation of coCartesian edges).**
Given `P : M' ⟶ M` and `f : M ⟶ Δ[1]` where both `f` and `P ≫ f` are Cartesian and coCartesian
fibrations and `P` carries `(P ≫ f)`-Cartesian edges to `f`-Cartesian edges, the induced square
of homotopy categories `correspondenceMateIso` is **left adjointable** (HTT Definitions
`7.3.1.1`/`7.3.1.2`) if and only if `P` carries every `(P ≫ f)`-coCartesian edge of `M'` to an
`f`-coCartesian edge of `M`. -/
theorem isLeftAdjointable_correspondence_iff_preservesCocartesian {M' M : SSet.{u}}
    (P : M' ⟶ M) (f : M ⟶ Δ[1])
    (hfC : IsCartesianFibration f) (hfCo : IsCocartesianFibration f)
    (hf'C : IsCartesianFibration (P ≫ f)) (hf'Co : IsCocartesianFibration (P ≫ f))
    {q : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    {q' : correspondenceFiber (P ≫ f) 1 ⟶ correspondenceFiber (P ≫ f) 0}
    (hqR : (strictIntervalCorrespondence f).IsAssociatedRight q)
    (hq'R : (strictIntervalCorrespondence (P ≫ f)).IsAssociatedRight q')
    (hPres : ∀ e : (Δ[1] : SSet.{u}) ⟶ M',
      IsCartesianEdge (P ≫ f) e → IsCartesianEdge f (e ≫ P)) :
    IsLeftAdjointableSquare (correspondenceMateIso P f hfC hf'C hqR hq'R hPres) ↔
      ∀ e : (Δ[1] : SSet.{u}) ⟶ M',
        IsCocartesianEdge (P ≫ f) e → IsCocartesianEdge f (e ≫ P) := by
  let : InnerFibration f := hfC.innerFibration
  let : InnerFibration (P ≫ f) := hf'C.innerFibration
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let : M'.Quasicategory := quasicategory_of_innerFibration (P ≫ f)
  let : (correspondenceFiber f 0).Quasicategory := quasicategory_correspondenceFiber f 0
  let : (correspondenceFiber f 1).Quasicategory := quasicategory_correspondenceFiber f 1
  let : (correspondenceFiber (P ≫ f) 0).Quasicategory := quasicategory_correspondenceFiber (P ≫ f) 0
  let : (correspondenceFiber (P ≫ f) 1).Quasicategory := quasicategory_correspondenceFiber (P ≫ f) 1
  obtain ⟨qL, hqL⟩ := (strictIntervalCorrespondence f).exists_isAssociatedLeft hfCo
  obtain ⟨q'L, hq'L⟩ := (strictIntervalCorrespondence (P ≫ f)).exists_isAssociatedLeft hf'Co
  let adj := correspondenceHomotopyAdjunction f hqL hqR
  let adj' := correspondenceHomotopyAdjunction (P ≫ f) hq'L hq'R
  let η := correspondenceMateIso P f hfC hf'C hqR hq'R hPres
  let iD := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0))
  let iC := pullback.fst f (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))
  let iD' := pullback.fst (P ≫ f) (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0))
  let iC' := pullback.fst (P ≫ f) (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))
  let p := correspondenceFiberMap P f 0
  let p' := correspondenceFiberMap P f 1
  have hF : ∀ x, IsCocartesianEdge f (SSet.yonedaEquiv.symm (leftCylinderEdge f hqL.choose x).edge) := fun x ↦ by
    rw [leftCylinderEdge_yoneda]; exact hqL.choose_spec x
  have hF' : ∀ x', IsCocartesianEdge (P ≫ f) (SSet.yonedaEquiv.symm (leftCylinderEdge (P ≫ f) hq'L.choose x').edge) := fun x' ↦ by
    rw [leftCylinderEdge_yoneda]; exact hq'L.choose_spec x'
  rw [IsLeftAdjointableSquare, isLeftAdjointable_iff_isIso_pushPullTransform adj adj' η]
  have hAppIso (D₀ : (correspondenceFiber (P ≫ f) 0) _⦋0⦌) :
      IsIso ((pushPullTransform adj adj' η.hom).app (HomotopyCategory.mk D₀)) ↔
        IsCocartesianEdge f (SSet.yonedaEquiv.symm (leftCylinderEdge (P ≫ f) hq'L.choose D₀).edge ≫ P) := by
    let Pφ : M.Edge (iD.app (op ⦋0⦌) (p.app (op ⦋0⦌) D₀))
        (iC.app (op ⦋0⦌) (p'.app (op ⦋0⦌) (q'L.app (op ⦋0⦌) D₀))) :=
      Edge.mk ((leftCylinderEdge (P ≫ f) hq'L.choose D₀).map P).edge
        (((leftCylinderEdge (P ≫ f) hq'L.choose D₀).map P).src_eq.trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 0) (op ⦋0⦌)) _).symm)
        (((leftCylinderEdge (P ≫ f) hq'L.choose D₀).map P).tgt_eq.trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 1) (op ⦋0⦌)) _).symm)
    have hEdgeEq : SSet.yonedaEquiv.symm Pφ.edge =
        SSet.yonedaEquiv.symm (leftCylinderEdge (P ≫ f) hq'L.choose D₀).edge ≫ P := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    rw [← hEdgeEq]
    exact (isCocartesianEdge_iff_isIso_factor f hfCo
      (leftCylinderEdge f hqL.choose (p.app (op ⦋0⦌) D₀)) Pφ (hF _) _
      (correspondencePushPull_factorization P f hfC hf'C hqL hqR hq'L hq'R hPres D₀)).symm
  constructor
  · intro hIso e he
    rcases stdSimplex_one_edge_cases (e ≫ P ≫ f) with hConst | hId
    · -- Degenerate base edge: `e` is an equivalence in `M'`, hence `e ≫ P` is an equivalence in `M`,
      -- hence `f`-coCartesian!
      let eEdge : M'.Edge _ _ := Edge.mk' (SSet.yonedaEquiv e)
      have heEq : SSet.yonedaEquiv.symm eEdge.edge = e := Equiv.symm_apply_apply _ _
      let p'Op := oppositeIntervalProjection (P ≫ f)
      have hp'Op : IsCartesianFibration p'Op :=
        isCartesianFibration_oppositeIntervalProjection (P ≫ f) hf'Co
      let : InnerFibration p'Op := hp'Op.innerFibration
      let : M'.op.Quasicategory := quasicategory_op
      let eOp := opEdge eEdge
      have heOpMap : SSet.yonedaEquiv.symm eOp.edge =
          LeanFormalizations.Quasicategories.opEdgeMap e := by
        rw [yonedaEquiv_symm_opEdge, heEq]
      have hBaseConst : e ≫ P ≫ f =
          SSet.const (stdSimplex.obj₀Equiv.symm (SSet.yonedaEquiv (e ≫ P ≫ f) 0)) := by
        apply stdSimplex_to_one_eq_const _ _
        intro k; fin_cases k
        · rfl
        · exact hConst.symm
      have hBaseOpConst : SSet.yonedaEquiv.symm (eOp.map p'Op).edge =
          SSet.const (stdSimplex.obj₀Equiv.symm (SSet.yonedaEquiv (e ≫ P ≫ f) 0).rev) := by
        rw [yonedaEquiv_symm_edge_map, heOpMap]
        dsimp only [p'Op, oppositeIntervalProjection, LeanFormalizations.Quasicategories.opEdgeMap]
        rw [Category.assoc, ← Category.assoc (SSet.opFunctor.map _), ← Functor.map_comp, hBaseConst]
        apply stdSimplex_to_one_eq_const _ _
        intro k
        generalize SSet.yonedaEquiv (e ≫ P ≫ f) 0 = c
        fin_cases c <;> fin_cases k <;> rfl
      have hBaseOpIso : IsIso (HomotopyCategory.homMk (eOp.map p'Op)) :=
        isIso_homMk_of_const_stdSimplex_one _ _ hBaseOpConst
      have heOpIso : IsIso (HomotopyCategory.homMk eOp) :=
        (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p'Op eOp).2
          ⟨(isPCartesianEdge_iff_shared _ _).2 ((isCartesianEdge_iff_shared _ _).1
            (heOpMap.symm ▸ (isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalProjection (P ≫ f) e).1 he)),
           hBaseOpIso⟩
      have : IsIso (HomotopyCategory.homMk eEdge) := (isIso_homMk_opEdge_iff eEdge).1 heOpIso
      have hPeIso : IsIso (HomotopyCategory.homMk (eEdge.map P)) := by
        have h : IsIso ((mapHomotopyCategory P).map (HomotopyCategory.homMk eEdge)) := inferInstance
        rwa [mapHomotopyCategory_map_homMk] at h
      -- An equivalence in `M` is `f`-coCartesian (via `oppositeIntervalProjection f`):
      let pOp := oppositeIntervalProjection f
      have hpOp : IsCartesianFibration pOp :=
        isCartesianFibration_oppositeIntervalProjection f hfCo
      let : InnerFibration pOp := hpOp.innerFibration
      let : M.op.Quasicategory := quasicategory_op
      let PeOp := opEdge (eEdge.map P)
      have hPeOpIso : IsIso (HomotopyCategory.homMk PeOp) := (isIso_homMk_opEdge_iff (eEdge.map P)).2 hPeIso
      have hPeOpCart := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map pOp PeOp).1 hPeOpIso).1
      rw [isPCartesianEdge_iff_shared] at hPeOpCart
      have hPeOpEq : SSet.yonedaEquiv.symm PeOp.edge =
          LeanFormalizations.Quasicategories.opEdgeMap (e ≫ P) := by
        rw [yonedaEquiv_symm_opEdge, yonedaEquiv_symm_edge_map, heEq]
      rw [isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalProjection f, ← hPeOpEq,
        isCartesianEdge_iff_shared]
      exact hPeOpCart
    · -- Forward edge `e ≫ (P ≫ f) = 𝟙 Δ[1]`: lift endpoints to `x' ∈ D'`, `y' ∈ C'`!
      have hx' : stdSimplex.δ (1 : Fin 2) ≫ e ≫ P ≫ f = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        rw [hId, Category.comp_id, stdSimplex.δ_one_eq_const]
      have hy' : stdSimplex.δ (0 : Fin 2) ≫ e ≫ P ≫ f = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        rw [hId, Category.comp_id, stdSimplex.δ_zero_eq_const]
      let x' : (correspondenceFiber (P ≫ f) 0) _⦋0⦌ :=
        SSet.yonedaEquiv (pullback.lift (stdSimplex.δ (1 : Fin 2) ≫ e) (𝟙 Δ[0])
          (by rw [Category.assoc, hx', Category.id_comp]))
      let y' : (correspondenceFiber (P ≫ f) 1) _⦋0⦌ :=
        SSet.yonedaEquiv (pullback.lift (stdSimplex.δ (0 : Fin 2) ≫ e) (𝟙 Δ[0])
          (by rw [Category.assoc, hy', Category.id_comp]))
      have hx'Eq : iD'.app (op ⦋0⦌) x' = M'.δ 1 (SSet.yonedaEquiv e) := by
        dsimp only [x']
        rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, stdSimplex.yonedaEquiv_δ_comp]
      have hy'Eq : iC'.app (op ⦋0⦌) y' = M'.δ 0 (SSet.yonedaEquiv e) := by
        dsimp only [y']
        rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, stdSimplex.yonedaEquiv_δ_comp]
      let eEdge : M'.Edge (iD'.app (op ⦋0⦌) x') (iC'.app (op ⦋0⦌) y') :=
        Edge.mk (SSet.yonedaEquiv e) hx'Eq.symm hy'Eq.symm
      obtain ⟨θ, hθ⟩ := (bijective_precomp_cocartesianEdge (P ≫ f)
        (leftCylinderEdge (P ≫ f) hq'L.choose x') (hF' x') y').2 (HomotopyCategory.homMk eEdge)
      have : IsIso θ := (isCocartesianEdge_iff_isIso_factor (P ≫ f) hf'Co
        (leftCylinderEdge (P ≫ f) hq'L.choose x') eEdge (hF' x') θ hθ).1
        (by simpa [eEdge] using he)
      let eM : M.Edge (iD.app (op ⦋0⦌) (p.app (op ⦋0⦌) x')) (iC.app (op ⦋0⦌) (p'.app (op ⦋0⦌) y')) :=
        Edge.mk (eEdge.map P).edge
          ((eEdge.map P).src_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 0) (op ⦋0⦌)) _).symm)
          ((eEdge.map P).tgt_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 1) (op ⦋0⦌)) _).symm)
      let PF' : M.Edge (iD.app (op ⦋0⦌) (p.app (op ⦋0⦌) x'))
          (iC.app (op ⦋0⦌) (p'.app (op ⦋0⦌) (q'L.app (op ⦋0⦌) x'))) :=
        Edge.mk ((leftCylinderEdge (P ≫ f) hq'L.choose x').map P).edge
          (((leftCylinderEdge (P ≫ f) hq'L.choose x').map P).src_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 0) (op ⦋0⦌)) _).symm)
          (((leftCylinderEdge (P ≫ f) hq'L.choose x').map P).tgt_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 1) (op ⦋0⦌)) _).symm)
      have hPF'Cocart : IsCocartesianEdge f (SSet.yonedaEquiv.symm PF'.edge) := by
        have hEq : SSet.yonedaEquiv.symm PF'.edge =
            SSet.yonedaEquiv.symm (leftCylinderEdge (P ≫ f) hq'L.choose x').edge ≫ P := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
        rw [hEq]
        exact (hAppIso x').1 inferInstance
      obtain ⟨u, rfl⟩ := homMk_surjective θ
      dsimp only at hθ
      rw [mapHomotopyCategory_map_homMk] at hθ
      obtain ⟨t⟩ := exists_compStruct_of_homMk_comp_eq hθ
      have hFacM : HomotopyCategory.homMk PF' ≫
          (mapHomotopyCategory iC).map ((mapHomotopyCategory p').map (HomotopyCategory.homMk u)) =
          HomotopyCategory.homMk eM := by
        rw [mapHomotopyCategory_comp_homMk]
        refine HomotopyCategory.homMk_comp_homMk
          (Edge.CompStruct.mk (P.app (op ⦋2⦌) t.simplex) ?_ ?_ ?_)
        · have hnat := ConcreteCategory.congr_hom (P.naturality (SimplexCategory.δ (2 : Fin 3)).op) t.simplex
          exact hnat.symm.trans (congrArg (P.app (op ⦋1⦌)) t.d₂)
        · change M.δ 0 (P.app (op ⦋2⦌) t.simplex) = ((u.map p').map iC).edge
          have hnat := ConcreteCategory.congr_hom (P.naturality (SimplexCategory.δ (0 : Fin 3)).op) t.simplex
          have hfst := ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 1) (op ⦋1⦌)) u.edge
          exact hnat.symm.trans ((congrArg (P.app (op ⦋1⦌)) t.d₀).trans hfst.symm)
        · change M.δ 1 (P.app (op ⦋2⦌) t.simplex) = eM.edge
          have hnat := ConcreteCategory.congr_hom (P.naturality (SimplexCategory.δ (1 : Fin 3)).op) t.simplex
          exact hnat.symm.trans (congrArg (P.app (op ⦋1⦌)) t.d₁)
      have hp'Iso : IsIso ((mapHomotopyCategory p').map (HomotopyCategory.homMk u)) :=
        Functor.map_isIso (mapHomotopyCategory p') (HomotopyCategory.homMk u)
      have heMCocart : IsCocartesianEdge f (SSet.yonedaEquiv.symm eM.edge) :=
        (isCocartesianEdge_iff_isIso_factor f hfCo PF' eM hPF'Cocart
          ((mapHomotopyCategory p').map (HomotopyCategory.homMk u)) hFacM).2 hp'Iso
      have heMEq : SSet.yonedaEquiv.symm eM.edge = e ≫ P := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl
      rwa [← heMEq]
  · intro hPresCo
    have : ∀ X' : (correspondenceFiber (P ≫ f) 0).HomotopyCategory,
        IsIso ((pushPullTransform adj adj' η.hom).app X') := by
      intro X'
      induction X' using HomotopyCategory.rec with
      | mk D₀ => exact (hAppIso D₀).2 (hPresCo _ (hF' D₀))
    exact NatIso.isIso_of_isIso_app _

end

end CorrespondenceCriterion

end HigherToposTheory
