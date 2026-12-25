module

public import HigherToposTheory.Chapter7.ProperGeometricMorphisms

/-!
# Composition of Proper Geometric Morphisms (HTT Proposition 7.3.1.6)

[HTT Proposition 7.3.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=770) (April 9, 2017,
printed pp. 752–753, PDF pp. 770–771) lists four closure properties of the proper geometric
morphisms of HTT Definition 7.3.1.4 (`IsProperGeometricMorphism`):

1. every equivalence of ∞-topoi is proper (`isProperGeometricMorphism_of_equivalence`);
2. properness is invariant under equivalence of geometric morphisms
   (`isProperGeometricMorphism_iff_of_areHomotopic`);
3. properness is stable under pullback (`isProperGeometricMorphism_of_isPullbackSquare`);
4. a composite `q_* ∘ p_*` of proper geometric morphisms is proper.

Clauses (1)–(3) are proved in `HigherToposTheory.Chapter7.ProperGeometricMorphisms`. This module
treats clause (4).

The printed argument for (4) stacks Cartesian rectangles. Given a Cartesian rectangle
`X'' → X' → X` over `Y'' → Y' → Z` whose right edge is `q_* ∘ p_*`, form the pullbacks
`W' = Y' ×_Z Y` and `W'' = Y'' ×_Z Y` and obtain a three-by-three grid
```
X'' ---> X' ---> X
 |       |       | p_*
 v       v       v
W'' ---> W' ---> Y
 |       |       | q_*
 v       v       v
Y'' ---> Y' ---> Z
```
whose upper and lower rectangles are Cartesian. Properness of `p_*` and of `q_*` makes the two left
squares left adjointable, and the left square of the original rectangle is their pasting.

The Book does not yet provide this argument in full, and this module does not add the missing
parts. Two inputs are isolated as named hypotheses:

* `HasCompositionGrids p q`: every Cartesian rectangle over `q_* ∘ p_*` extends to a grid as above,
  that is, `G : Δ[2] ⊗ Δ[2] ⟶ rTop` with `gridOuterRectangle G = R`, Cartesian upper rectangle over
  `p_*`, and Cartesian lower rectangle over `q_*`. Constructing such grids needs pullbacks in the
  ∞-category of ∞-topoi (HTT Proposition 6.3.4.6), which the Book does not provide yet.
* `ToposPrismCoherence`: for every prism `P : Δ[1] ⊗ Δ[2] ⟶ rTop`, the comparison isomorphism
  `toposSquareIso` of its outer square is a pasting of the comparison isomorphisms of its two
  inner squares (`IsCoherentToposPrism`). The three squares have their own corner ∞-topoi, so the
  shared corners are matched by equivalences of homotopy categories and the shared horizontal
  functors by isomorphisms along them, and the outer vertical functors are matched with the
  composite vertical functors by isomorphisms. This is the 3-simplex coherence of the
  homotopy-category comparisons in `rTop`. The comparison isomorphisms are built from private
  2-simplex data in `HigherToposTheory.Chapter7.ProperGeometricMorphisms`, so this module cannot
  unfold them.

Under those two hypotheses the remaining step, the mate algebra, is proved here without further
assumptions:

* `pushPullTransform_conj` and `isLeftAdjointable_conj`: conjugating a square along natural
  isomorphisms of its vertical functors changes the push-pull transformation for the *given*
  adjunctions by whiskering with those isomorphisms, so left adjointability is preserved.
* `pasteHorizontalIso` and `isLeftAdjointable_pasteHorizontalIso`: the pasting of
  `isLeftAdjointable_paste_horizontal` as a named isomorphism.
* `isLeftAdjointable_of_isEquivalence_vertical_of_adjunction` and
  `isLeftAdjointable_of_isEquivalence_vertical_of_adjunction_top`: a square with equivalences as
  vertical functors is left adjointable once one of its horizontal functors has a left adjoint.
* `isLeftAdjointableToposSquare_prismOuterSquare`: in a coherent prism in `rTop`, left
  adjointability of both inner squares implies left adjointability of the outer square.
* `isProperGeometricMorphism_comp`: **HTT Proposition 7.3.1.6(4)**, assuming
  `HasCompositionGrids p q` and `ToposPrismCoherence`.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory.CoherentNerveBoundaryFillers
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory

/-! ### Conjugating left adjointable squares along their vertical functors -/

section MateAlgebra

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C' : Type u₁} [Category.{v₁} C'] {D' : Type u₂} [Category.{v₂} D']
  {C : Type u₃} [Category.{v₃} C] {D : Type u₄} [Category.{v₄} D]

/-- Conjugating a square `η : q'_* ⋙ p₂ ⟶ p'₂ ⋙ q_*` along natural transformations `α : p ⟶ p₂`
and `β : p'₂ ⟶ p'` of its vertical functors changes the push-pull transformation for the given
adjunctions `adj : q^* ⊣ q_*` and `adj' : q'^* ⊣ q'_*` by whiskering:
`γ(q' ◁ α ≫ η ≫ β ▷ q) = (α ▷ q^*) ≫ γ(η) ≫ (q'^* ◁ β)`. -/
theorem pushPullTransform_conj {p' p'₂ : C' ⥤ C} {q' : C' ⥤ D'} {p p₂ : D' ⥤ D} {q : C ⥤ D}
    {qL : D ⥤ C} {q'L : D' ⥤ C'} (adj : qL ⊣ q) (adj' : q'L ⊣ q')
    (α : p ⟶ p₂) (β : p'₂ ⟶ p') (η : q' ⋙ p₂ ⟶ p'₂ ⋙ q) :
    pushPullTransform adj adj'
        (Functor.whiskerLeft q' α ≫ η ≫ Functor.whiskerRight β q) =
      Functor.whiskerRight α qL ≫ pushPullTransform adj adj' η ≫
        Functor.whiskerLeft q'L β := by
  ext X
  simp only [pushPullTransform_app, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.comp_obj, Functor.map_comp, Category.assoc]
  have hα := α.naturality (adj'.unit.app X)
  have hβ := adj.counit.naturality (β.app (q'L.obj X))
  dsimp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map] at hα hβ
  rw [hβ, ← Category.assoc (qL.map (p.map _)), ← qL.map_comp, hα, qL.map_comp, Category.assoc]

/-- Left adjointability (HTT Definition 7.3.1.1) is invariant under conjugating a square
`η : q'_* ⋙ p₂ ≅ p'₂ ⋙ q_*` along natural isomorphisms `α : p ≅ p₂` and `β : p' ≅ p'₂` of its
vertical functors. -/
theorem isLeftAdjointable_conj {p' p'₂ : C' ⥤ C} {q' : C' ⥤ D'} {p p₂ : D' ⥤ D} {q : C ⥤ D}
    (η : q' ⋙ p₂ ≅ p'₂ ⋙ q) (α : p ≅ p₂) (β : p' ≅ p'₂) (h : IsLeftAdjointable η) :
    IsLeftAdjointable
      (Functor.isoWhiskerLeft q' α ≪≫ η ≪≫ Functor.isoWhiskerRight β.symm q) := by
  obtain ⟨qL, q'L, adj, adj', hIso⟩ := h
  refine ⟨qL, q'L, adj, adj', ?_⟩
  change IsIso (pushPullTransform adj adj'
    (Functor.whiskerLeft q' α.hom ≫ η.hom ≫ Functor.whiskerRight β.inv q))
  rw [pushPullTransform_conj]
  infer_instance

/-- The horizontal pasting (along the vertical functors) of squares
`η₁ : q''_* ⋙ p₁ ≅ p'₁ ⋙ q'_*` and `η₂ : q'_* ⋙ p₂ ≅ p'₂ ⋙ q_*`, as in
`isLeftAdjointable_paste_horizontal`. -/
@[expose] def pasteHorizontalIso
    {C'' : Type*} [Category* C''] {D'' : Type*} [Category* D'']
    {p'₁ : C'' ⥤ C'} {p'₂ : C' ⥤ C} {p₁ : D'' ⥤ D'} {p₂ : D' ⥤ D}
    {q'' : C'' ⥤ D''} {q' : C' ⥤ D'} {q : C ⥤ D}
    (η₁ : q'' ⋙ p₁ ≅ p'₁ ⋙ q') (η₂ : q' ⋙ p₂ ≅ p'₂ ⋙ q) :
    q'' ⋙ (p₁ ⋙ p₂) ≅ (p'₁ ⋙ p'₂) ⋙ q :=
  (Functor.associator q'' p₁ p₂).symm ≪≫
    Functor.isoWhiskerRight η₁ p₂ ≪≫
    Functor.associator p'₁ q' p₂ ≪≫
    Functor.isoWhiskerLeft p'₁ η₂ ≪≫
    (Functor.associator p'₁ p'₂ q).symm

theorem isLeftAdjointable_pasteHorizontalIso
    {C'' : Type*} [Category* C''] {D'' : Type*} [Category* D'']
    {p'₁ : C'' ⥤ C'} {p'₂ : C' ⥤ C} {p₁ : D'' ⥤ D'} {p₂ : D' ⥤ D}
    {q'' : C'' ⥤ D''} {q' : C' ⥤ D'} {q : C ⥤ D}
    (η₁ : q'' ⋙ p₁ ≅ p'₁ ⋙ q') (η₂ : q' ⋙ p₂ ≅ p'₂ ⋙ q)
    (h₁ : IsLeftAdjointable η₁) (h₂ : IsLeftAdjointable η₂) :
    IsLeftAdjointable (pasteHorizontalIso η₁ η₂) :=
  isLeftAdjointable_paste_horizontal η₁ η₂ h₁ h₂

/-- A square `τ : q'_* ⋙ e ≅ e' ⋙ q_*` whose vertical functors `e` and `e'` are equivalences is left
adjointable as soon as `q_*` has a left adjoint; a left adjoint of `q'_*` is produced from it. -/
theorem isLeftAdjointable_of_isEquivalence_vertical_of_adjunction
    {e' : C' ⥤ C} {q' : C' ⥤ D'} {e : D' ⥤ D} {q : C ⥤ D}
    [e'.IsEquivalence] [e.IsEquivalence] {qL : D ⥤ C} (adj : qL ⊣ q)
    (τ : q' ⋙ e ≅ e' ⋙ q) :
    IsLeftAdjointable τ := by
  let E := e.asEquivalence
  let E' := e'.asEquivalence
  have adjBig : (e ⋙ qL) ⋙ E'.inverse ⊣ e' ⋙ (q ⋙ E.inverse) :=
    (E.toAdjunction.comp adj).comp E'.symm.toAdjunction
  let iso : q' ≅ e' ⋙ (q ⋙ E.inverse) :=
    (Functor.rightUnitor q').symm ≪≫ Functor.isoWhiskerLeft q' E.unitIso ≪≫
      (Functor.associator q' e E.inverse).symm ≪≫ Functor.isoWhiskerRight τ E.inverse ≪≫
      Functor.associator e' q E.inverse
  exact ProperGeometricMorphisms.isLeftAdjointable_of_isEquivalence_vertical adj
    (adjBig.ofNatIsoRight iso.symm) τ

/-- A square `τ : q'_* ⋙ e ≅ e' ⋙ q_*` whose vertical functors `e` and `e'` are equivalences is left
adjointable as soon as `q'_*` has a left adjoint; a left adjoint of `q_*` is produced from it. -/
theorem isLeftAdjointable_of_isEquivalence_vertical_of_adjunction_top
    {e' : C' ⥤ C} {q' : C' ⥤ D'} {e : D' ⥤ D} {q : C ⥤ D}
    [e'.IsEquivalence] [e.IsEquivalence] {q'L : D' ⥤ C'} (adj' : q'L ⊣ q')
    (τ : q' ⋙ e ≅ e' ⋙ q) :
    IsLeftAdjointable τ := by
  let E := e.asEquivalence
  let E' := e'.asEquivalence
  have adjBig : (E.inverse ⋙ q'L) ⋙ e' ⊣ E'.inverse ⋙ (q' ⋙ e) :=
    (E.symm.toAdjunction.comp adj').comp E'.toAdjunction
  let iso : q ≅ E'.inverse ⋙ (q' ⋙ e) :=
    (Functor.leftUnitor q).symm ≪≫ Functor.isoWhiskerRight E'.counitIso.symm q ≪≫
      Functor.associator E'.inverse e' q ≪≫ Functor.isoWhiskerLeft E'.inverse τ.symm
  exact ProperGeometricMorphisms.isLeftAdjointable_of_isEquivalence_vertical
    (adjBig.ofNatIsoRight iso.symm) adj' τ

end MateAlgebra

namespace ProperGeometricMorphisms

universe u

noncomputable section

/-! ### Prisms in `rTop` -/

section Prism

variable (P : (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u})

/-- The upper square `{0, 1} × {0, 1}` of a prism `P : Δ[1] ⊗ Δ[2] ⟶ rTop.{u}`. -/
@[expose] def prismTopSquare : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
  ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3)) ≫ P

/-- The lower square `{0, 1} × {1, 2}` of a prism `P : Δ[1] ⊗ Δ[2] ⟶ rTop.{u}`. -/
@[expose] def prismBottomSquare : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
  ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)) ≫ P

/-- The outer square `{0, 1} × {0, 2}` of a prism `P : Δ[1] ⊗ Δ[2] ⟶ rTop.{u}`. -/
@[expose] def prismOuterSquare : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
  ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ P

/-- A prism `P : Δ[1] ⊗ Δ[2] ⟶ rTop.{u}` is *coherent* if the comparison isomorphism
`toposSquareIso` of its outer square is a pasting of the comparison isomorphisms of its upper and
lower squares, in the following sense. The three squares have their own corner ∞-topoi, so the
shared corners are identified by equivalences of homotopy categories `e₀₀, e₁₀` (outer row `0` to
upper row `0`), `e₀₁, e₁₁` (upper row `1` to lower row `0`) and `f₀₁, f₁₁` (lower row `1` to outer
row `1`), together with isomorphisms `τ₀, τ₁, τ₂` identifying the shared horizontal functors along
them. The outer comparison isomorphism is required to be the vertical pasting of
`τ₀, toposSquareIso (prismTopSquare P), τ₁, toposSquareIso (prismBottomSquare P), τ₂`, conjugated
by isomorphisms `α` and `β` from the outer vertical functors to the composite vertical
functors. -/
@[expose] def IsCoherentToposPrism : Prop :=
  ∃ (e₀₀ : (squareCorner (prismOuterSquare P) 0 0).HomotopyCategory ⥤
        (squareCorner (prismTopSquare P) 0 0).HomotopyCategory)
    (e₁₀ : (squareCorner (prismOuterSquare P) 1 0).HomotopyCategory ⥤
        (squareCorner (prismTopSquare P) 1 0).HomotopyCategory)
    (e₀₁ : (squareCorner (prismTopSquare P) 0 1).HomotopyCategory ⥤
        (squareCorner (prismBottomSquare P) 0 0).HomotopyCategory)
    (e₁₁ : (squareCorner (prismTopSquare P) 1 1).HomotopyCategory ⥤
        (squareCorner (prismBottomSquare P) 1 0).HomotopyCategory)
    (f₀₁ : (squareCorner (prismBottomSquare P) 0 1).HomotopyCategory ⥤
        (squareCorner (prismOuterSquare P) 0 1).HomotopyCategory)
    (f₁₁ : (squareCorner (prismBottomSquare P) 1 1).HomotopyCategory ⥤
        (squareCorner (prismOuterSquare P) 1 1).HomotopyCategory)
    (_ : e₀₀.IsEquivalence) (_ : e₁₀.IsEquivalence) (_ : e₀₁.IsEquivalence)
    (_ : e₁₁.IsEquivalence) (_ : f₀₁.IsEquivalence) (_ : f₁₁.IsEquivalence)
    (τ₀ : mapHomotopyCategory (squareTop (prismOuterSquare P)) ⋙ e₁₀ ≅
      e₀₀ ⋙ mapHomotopyCategory (squareTop (prismTopSquare P)))
    (τ₁ : mapHomotopyCategory (squareBottom (prismTopSquare P)) ⋙ e₁₁ ≅
      e₀₁ ⋙ mapHomotopyCategory (squareTop (prismBottomSquare P)))
    (τ₂ : mapHomotopyCategory (squareBottom (prismBottomSquare P)) ⋙ f₁₁ ≅
      f₀₁ ⋙ mapHomotopyCategory (squareBottom (prismOuterSquare P)))
    (α : mapHomotopyCategory (squareRight (prismOuterSquare P)) ≅
      e₁₀ ⋙ (mapHomotopyCategory (squareRight (prismTopSquare P)) ⋙
        (e₁₁ ⋙ (mapHomotopyCategory (squareRight (prismBottomSquare P)) ⋙ f₁₁))))
    (β : mapHomotopyCategory (squareLeft (prismOuterSquare P)) ≅
      e₀₀ ⋙ (mapHomotopyCategory (squareLeft (prismTopSquare P)) ⋙
        (e₀₁ ⋙ (mapHomotopyCategory (squareLeft (prismBottomSquare P)) ⋙ f₀₁)))),
    toposSquareIso (prismOuterSquare P) =
      Functor.isoWhiskerLeft (mapHomotopyCategory (squareTop (prismOuterSquare P))) α ≪≫
        pasteHorizontalIso τ₀ (pasteHorizontalIso (toposSquareIso (prismTopSquare P))
          (pasteHorizontalIso τ₁ (pasteHorizontalIso (toposSquareIso (prismBottomSquare P))
            τ₂))) ≪≫
        Functor.isoWhiskerRight β.symm (mapHomotopyCategory (squareBottom (prismOuterSquare P)))

/-- In a coherent prism in `rTop.{u}`, if the upper and lower squares are left adjointable, then so
is the outer square. -/
theorem isLeftAdjointableToposSquare_prismOuterSquare (hP : IsCoherentToposPrism P)
    (hTop : IsLeftAdjointableToposSquare (prismTopSquare P))
    (hBottom : IsLeftAdjointableToposSquare (prismBottomSquare P)) :
    IsLeftAdjointableToposSquare (prismOuterSquare P) := by
  obtain ⟨e₀₀, e₁₀, e₀₁, e₁₁, f₀₁, f₁₁, _, _, _, _, _, _, τ₀, τ₁, τ₂, α, β, hη⟩ := hP
  unfold IsLeftAdjointableToposSquare IsLeftAdjointableSquare at *
  have hTop' := hTop
  have hBottom' := hBottom
  obtain ⟨_, _, _, tAdj', _⟩ := hTop'
  obtain ⟨_, _, bAdj, bAdj', _⟩ := hBottom'
  rw [hη]
  refine isLeftAdjointable_conj _ α β ?_
  refine isLeftAdjointable_pasteHorizontalIso _ _
    (isLeftAdjointable_of_isEquivalence_vertical_of_adjunction tAdj' τ₀) ?_
  refine isLeftAdjointable_pasteHorizontalIso _ _ hTop ?_
  refine isLeftAdjointable_pasteHorizontalIso _ _
    (isLeftAdjointable_of_isEquivalence_vertical_of_adjunction bAdj' τ₁) ?_
  exact isLeftAdjointable_pasteHorizontalIso _ _ hBottom
    (isLeftAdjointable_of_isEquivalence_vertical_of_adjunction_top bAdj τ₂)

end Prism

/-- The coherence of comparison isomorphisms in `rTop`: every prism `P : Δ[1] ⊗ Δ[2] ⟶ rTop.{u}` is
coherent (`IsCoherentToposPrism`). This module uses it only as a hypothesis. -/
@[expose] def ToposPrismCoherence : Prop :=
  ∀ P : (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u}, IsCoherentToposPrism P

/-! ### Shared corners and horizontal edges of the squares of a prism

The three squares of a prism share corners and horizontal edges. The lemmas below identify them,
and transport the shared horizontal functors to natural isomorphisms of homotopy categories along
equivalences. They supply the data `e₀₀, …, f₁₁` and `τ₀, τ₁, τ₂` of `IsCoherentToposPrism`. The
remaining part of that predicate, the equation between comparison isomorphisms, is not proved
here. -/

section PrismFaces

variable (P : (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u})

/-- Row `0` of the outer square of a prism is row `0` of its upper square. -/
theorem squareCornerVertex_prismOuterSquare_zero (i : Fin 2) :
    squareCornerVertex (prismOuterSquare P) i 0 = squareCornerVertex (prismTopSquare P) i 0 := by
  unfold squareCornerVertex prismOuterSquare prismTopSquare
  simp only [Category.assoc]
  change (P ≫ rTop.ι).app (op ⦋0⦌)
      (((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)).app (op ⦋0⦌) _) =
    (P ≫ rTop.ι).app (op ⦋0⦌)
      (((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3)).app (op ⦋0⦌) _)
  apply congrArg ((P ≫ rTop.ι).app (op ⦋0⦌))
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

/-- Row `1` of the upper square of a prism is row `0` of its lower square. -/
theorem squareCornerVertex_prismTopSquare_one (i : Fin 2) :
    squareCornerVertex (prismTopSquare P) i 1 = squareCornerVertex (prismBottomSquare P) i 0 := by
  unfold squareCornerVertex prismTopSquare prismBottomSquare
  simp only [Category.assoc]
  change (P ≫ rTop.ι).app (op ⦋0⦌)
      (((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3)).app (op ⦋0⦌) _) =
    (P ≫ rTop.ι).app (op ⦋0⦌)
      (((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)).app (op ⦋0⦌) _)
  apply congrArg ((P ≫ rTop.ι).app (op ⦋0⦌))
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

/-- Row `1` of the lower square of a prism is row `1` of its outer square. -/
theorem squareCornerVertex_prismBottomSquare_one (i : Fin 2) :
    squareCornerVertex (prismBottomSquare P) i 1 =
      squareCornerVertex (prismOuterSquare P) i 1 := by
  unfold squareCornerVertex prismBottomSquare prismOuterSquare
  simp only [Category.assoc]
  change (P ≫ rTop.ι).app (op ⦋0⦌)
      (((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)).app (op ⦋0⦌) _) =
    (P ≫ rTop.ι).app (op ⦋0⦌)
      (((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)).app (op ⦋0⦌) _)
  apply congrArg ((P ≫ rTop.ι).app (op ⦋0⦌))
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

private theorem ι₀_whiskerLeft_δ_one :
    (SSet.ι₀ : (Δ[1] : SSet.{u + 2}) ⟶ _) ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)) =
      SSet.ι₀ ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, SSet.ι₀_snd_assoc]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext; intro k; fin_cases k <;> rfl

private theorem ι₁_whiskerLeft_δ_two :
    (SSet.ι₁ : (Δ[1] : SSet.{u + 2}) ⟶ _) ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3)) =
      SSet.ι₀ ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, SSet.ι₀_snd_assoc,
      SSet.ι₁_snd_assoc]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext; intro k; fin_cases k <;> rfl

private theorem ι₁_whiskerLeft_δ_zero :
    (SSet.ι₁ : (Δ[1] : SSet.{u + 2}) ⟶ _) ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)) =
      SSet.ι₁ ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, SSet.ι₁_snd_assoc]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext; intro k; fin_cases k <;> rfl

/-- The top edge of the outer square of a prism is the top edge of its upper square. -/
theorem squareTopEdge_prismOuterSquare :
    squareTopEdge (prismOuterSquare P) = squareTopEdge (prismTopSquare P) := by
  unfold squareTopEdge prismOuterSquare prismTopSquare
  rw [← Category.assoc, ← Category.assoc, ι₀_whiskerLeft_δ_one]

/-- The bottom edge of the upper square of a prism is the top edge of its lower square. -/
theorem squareBottomEdge_prismTopSquare :
    squareBottomEdge (prismTopSquare P) = squareTopEdge (prismBottomSquare P) := by
  unfold squareBottomEdge squareTopEdge prismTopSquare prismBottomSquare
  rw [← Category.assoc, ← Category.assoc, ι₁_whiskerLeft_δ_two]

/-- The bottom edge of the lower square of a prism is the bottom edge of its outer square. -/
theorem squareBottomEdge_prismBottomSquare :
    squareBottomEdge (prismBottomSquare P) = squareBottomEdge (prismOuterSquare P) := by
  unfold squareBottomEdge prismBottomSquare prismOuterSquare
  rw [← Category.assoc, ← Category.assoc, ι₁_whiskerLeft_δ_zero]

/-- The triangular side of a prism over vertex `i` of the first `Δ[1]` factor. -/
@[expose] def prismSideTriangle (i : Fin 2) :
    (Δ[2] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] :=
  lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨![i, i, i], by
        intro a b h
        fin_cases a <;> fin_cases b <;> exact le_rfl⟩)) (𝟙 _)

/-- The tetrahedron of a prism at step `k`, with the tensor factors swapped to the prism's
`Δ[1] ⊗ Δ[2]` convention. -/
@[expose] def prismTetrahedronSimplex (k : Fin 3) :
    (Δ[3] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] :=
  prismSimplex k ≫ (β_ (Δ[2] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom

set_option backward.isDefEq.respectTransparency false in
theorem δ_three_prismTetrahedronSimplex_zero :
    stdSimplex.δ (3 : Fin 4) ≫ prismTetrahedronSimplex.{u} 0 =
      squareUpperTriangle ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
set_option backward.isDefEq.respectTransparency false in
theorem δ_two_prismTetrahedronSimplex_zero :
    stdSimplex.δ (2 : Fin 4) ≫ prismTetrahedronSimplex.{u} 0 =
      squareUpperTriangle ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem δ_zero_prismTetrahedronSimplex_zero :
    stdSimplex.δ (0 : Fin 4) ≫ prismTetrahedronSimplex.{u} 0 = prismSideTriangle 1 := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem δ_three_prismTetrahedronSimplex_one :
    stdSimplex.δ (3 : Fin 4) ≫ prismTetrahedronSimplex.{u} 1 =
      squareLowerTriangle ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem δ_zero_prismTetrahedronSimplex_one :
    stdSimplex.δ (0 : Fin 4) ≫ prismTetrahedronSimplex.{u} 1 =
      squareUpperTriangle ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem δ_three_prismTetrahedronSimplex_two :
    stdSimplex.δ (3 : Fin 4) ≫ prismTetrahedronSimplex.{u} 2 = prismSideTriangle 0 := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem δ_one_prismTetrahedronSimplex_two :
    stdSimplex.δ (1 : Fin 4) ≫ prismTetrahedronSimplex.{u} 2 =
      squareLowerTriangle ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem δ_zero_prismTetrahedronSimplex_two :
    stdSimplex.δ (0 : Fin 4) ≫ prismTetrahedronSimplex.{u} 2 =
      squareLowerTriangle ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
set_option backward.isDefEq.respectTransparency false in
/-- The first internal triangular face is shared by the first two prism tetrahedra. -/
theorem δ_one_prismTetrahedronSimplex_zero_eq_one :
    stdSimplex.δ (1 : Fin 4) ≫ prismTetrahedronSimplex.{u} 0 =
      stdSimplex.δ (1 : Fin 4) ≫ prismTetrahedronSimplex.{u} 1 := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- The second internal triangular face is shared by the last two prism tetrahedra. -/
theorem δ_two_prismTetrahedronSimplex_one_eq_two :
    stdSimplex.δ (2 : Fin 4) ≫ prismTetrahedronSimplex.{u} 1 =
      stdSimplex.δ (2 : Fin 4) ≫ prismTetrahedronSimplex.{u} 2 := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl

private theorem δ_two_prismSideTriangle (i : Fin 2) :
    stdSimplex.δ (2 : Fin 3) ≫ prismSideTriangle.{u} i =
      leftCylinderEndpoint i Δ[1] ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
  · simp [prismSideTriangle, leftCylinderEndpoint]

private theorem δ_zero_prismSideTriangle (i : Fin 2) :
    stdSimplex.δ (0 : Fin 3) ≫ prismSideTriangle.{u} i =
      leftCylinderEndpoint i Δ[1] ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
  · simp [prismSideTriangle, leftCylinderEndpoint]

private theorem δ_one_prismSideTriangle (i : Fin 2) :
    stdSimplex.δ (1 : Fin 3) ≫ prismSideTriangle.{u} i =
      leftCylinderEndpoint i Δ[1] ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
  · simp [prismSideTriangle, leftCylinderEndpoint]

/-- The underlying `2`-simplex on a triangular side of a prism. -/
@[expose] def prismSideSimplex (i : Fin 2) : (Δ[2] : SSet.{u + 2}) ⟶ rTop.{u} :=
  prismSideTriangle i ≫ P

theorem δ_two_prismSideSimplex_right :
    stdSimplex.δ (2 : Fin 3) ≫ prismSideSimplex P 1 = squareRightEdge (prismTopSquare P) := by
  unfold prismSideSimplex squareRightEdge prismTopSquare
  rw [← Category.assoc, δ_two_prismSideTriangle]
  rfl

theorem δ_zero_prismSideSimplex_right :
    stdSimplex.δ (0 : Fin 3) ≫ prismSideSimplex P 1 = squareRightEdge (prismBottomSquare P) := by
  unfold prismSideSimplex squareRightEdge prismBottomSquare
  rw [← Category.assoc, δ_zero_prismSideTriangle]
  rfl

theorem δ_one_prismSideSimplex_right :
    stdSimplex.δ (1 : Fin 3) ≫ prismSideSimplex P 1 = squareRightEdge (prismOuterSquare P) := by
  unfold prismSideSimplex squareRightEdge prismOuterSquare
  rw [← Category.assoc, δ_one_prismSideTriangle]
  rfl

theorem δ_two_prismSideSimplex_left :
    stdSimplex.δ (2 : Fin 3) ≫ prismSideSimplex P 0 = squareLeftEdge (prismTopSquare P) := by
  unfold prismSideSimplex squareLeftEdge prismTopSquare
  rw [← Category.assoc, δ_two_prismSideTriangle]
  rfl

theorem δ_zero_prismSideSimplex_left :
    stdSimplex.δ (0 : Fin 3) ≫ prismSideSimplex P 0 = squareLeftEdge (prismBottomSquare P) := by
  unfold prismSideSimplex squareLeftEdge prismBottomSquare
  rw [← Category.assoc, δ_zero_prismSideTriangle]
  rfl

theorem δ_one_prismSideSimplex_left :
    stdSimplex.δ (1 : Fin 3) ≫ prismSideSimplex P 0 = squareLeftEdge (prismOuterSquare P) := by
  unfold prismSideSimplex squareLeftEdge prismOuterSquare
  rw [← Category.assoc, δ_one_prismSideTriangle]
  rfl
/-- The right vertical functor of the lower square, transported to the target of the upper
square's right vertical functor. -/
@[expose] def prismRightBottomFunctor :
    squareCorner (prismTopSquare P) 1 1 ⟶ squareCorner (prismOuterSquare P) 1 1 :=
  eqToHom (congrArg vertexCarrier (squareCornerVertex_prismTopSquare_one P 1)) ≫
    squareRight (prismBottomSquare P) ≫
      eqToHom (congrArg vertexCarrier (squareCornerVertex_prismBottomSquare_one P 1))

/-- The right vertical functor of the outer square, transported to the outer endpoints of the
composite right vertical functor. -/
@[expose] def prismRightOuterFunctor :
    squareCorner (prismTopSquare P) 1 0 ⟶ squareCorner (prismOuterSquare P) 1 1 :=
  eqToHom (congrArg vertexCarrier (squareCornerVertex_prismOuterSquare_zero P 1)).symm ≫
    squareRight (prismOuterSquare P)

set_option backward.isDefEq.respectTransparency false in
/-- The triangular right face of a prism compares its outer right vertical functor with the
composite of the right vertical functors of the upper and lower squares. -/
def prismRightComparison :
    mapHomotopyCategory (prismRightOuterFunctor P) ≅
      mapHomotopyCategory (squareRight (prismTopSquare P)) ⋙
        mapHomotopyCategory (prismRightBottomFunctor P) := by
  apply natIsoOfTwoSimplex (prismSideSimplex P 1 ≫ rTop.ι)
  · rw [← Category.assoc, δ_two_prismSideSimplex_right]
    exact coherentEdge_eq_symm (squareRightEdge (prismTopSquare P) ≫ rTop.ι)
      (squareRightEdge_src (prismTopSquare P)) (squareRightEdge_tgt (prismTopSquare P))
  · rw [← Category.assoc, δ_zero_prismSideSimplex_right]
    have hsrc := (squareRightEdge_src (prismBottomSquare P)).trans
      (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismTopSquare_one P 1))
    have htgt := (squareRightEdge_tgt (prismBottomSquare P)).trans
      (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismBottomSquare_one P 1))
    have h := coherentEdge_eq_symm (squareRightEdge (prismBottomSquare P) ≫ rTop.ι)
      hsrc htgt
    rw [h]
    congr 1
  · rw [← Category.assoc, δ_one_prismSideSimplex_right]
    have hsrc := (squareRightEdge_src (prismOuterSquare P)).trans
      (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismOuterSquare_zero P 1))
    have h := coherentEdge_eq_symm (squareRightEdge (prismOuterSquare P) ≫ rTop.ι)
      hsrc (squareRightEdge_tgt (prismOuterSquare P))
    rw [h]
    congr 1
/-- The boundary of the right triangular side of a prism. -/
@[expose] def prismRightSideBoundary :
    (∂Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
  (boundary 2).ι ≫ prismSideSimplex P 1 ≫ rTop.ι

/-- The right triangular side filler of a prism. -/
@[expose] def prismRightSideFiller : NerveFillers (prismRightSideBoundary P) :=
  ⟨prismSideSimplex P 1 ≫ rTop.ι, by simp [prismRightSideBoundary]⟩

theorem prismRightSideFiller_face_two :
    stdSimplex.δ (2 : Fin 3) ≫ (prismRightSideFiller P).val =
      ((catInfinity.edgeEquiv.{u + 1} (squareCornerCat (prismTopSquare P) 1 0)
        (squareCornerCat (prismTopSquare P) 1 1)).symm (squareRight (prismTopSquare P))).val := by
  change stdSimplex.δ (2 : Fin 3) ≫ prismSideSimplex P 1 ≫ rTop.ι = _
  rw [← Category.assoc, δ_two_prismSideSimplex_right]
  exact coherentEdge_eq_symm (squareRightEdge (prismTopSquare P) ≫ rTop.ι)
    (squareRightEdge_src (prismTopSquare P)) (squareRightEdge_tgt (prismTopSquare P))

theorem prismRightSideFiller_face_zero :
    stdSimplex.δ (0 : Fin 3) ≫ (prismRightSideFiller P).val =
      ((catInfinity.edgeEquiv.{u + 1} (squareCornerCat (prismTopSquare P) 1 1)
        (squareCornerCat (prismOuterSquare P) 1 1)).symm (prismRightBottomFunctor P)).val := by
  change stdSimplex.δ (0 : Fin 3) ≫ prismSideSimplex P 1 ≫ rTop.ι = _
  rw [← Category.assoc, δ_zero_prismSideSimplex_right]
  have hsrc := (squareRightEdge_src (prismBottomSquare P)).trans
    (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismTopSquare_one P 1))
  have htgt := (squareRightEdge_tgt (prismBottomSquare P)).trans
    (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismBottomSquare_one P 1))
  have h := coherentEdge_eq_symm (squareRightEdge (prismBottomSquare P) ≫ rTop.ι) hsrc htgt
  rw [h]
  congr 1

theorem prismRightSideFiller_face_one :
    stdSimplex.δ (1 : Fin 3) ≫ (prismRightSideFiller P).val =
      ((catInfinity.edgeEquiv.{u + 1} (squareCornerCat (prismTopSquare P) 1 0)
        (squareCornerCat (prismOuterSquare P) 1 1)).symm (prismRightOuterFunctor P)).val := by
  change stdSimplex.δ (1 : Fin 3) ≫ prismSideSimplex P 1 ≫ rTop.ι = _
  rw [← Category.assoc, δ_one_prismSideSimplex_right]
  have hsrc := (squareRightEdge_src (prismOuterSquare P)).trans
    (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismOuterSquare_zero P 1))
  have h := coherentEdge_eq_symm (squareRightEdge (prismOuterSquare P) ≫ rTop.ι)
    hsrc (squareRightEdge_tgt (prismOuterSquare P))
  rw [h]
  congr 1

theorem prismRightSideBoundary_face_two :
    boundary.ι 2 ≫ prismRightSideBoundary P =
      ((catInfinity.edgeEquiv.{u + 1} (squareCornerCat (prismTopSquare P) 1 0)
        (squareCornerCat (prismTopSquare P) 1 1)).symm (squareRight (prismTopSquare P))).val := by
  change boundary.ι 2 ≫ ((boundary 2).ι ≫ prismSideSimplex P 1 ≫ rTop.ι) = _
  rw [← Category.assoc, boundary.ι_ι]
  exact prismRightSideFiller_face_two P

theorem prismRightSideBoundary_face_zero :
    boundary.ι 0 ≫ prismRightSideBoundary P =
      ((catInfinity.edgeEquiv.{u + 1} (squareCornerCat (prismTopSquare P) 1 1)
        (squareCornerCat (prismOuterSquare P) 1 1)).symm (prismRightBottomFunctor P)).val := by
  change boundary.ι 0 ≫ ((boundary 2).ι ≫ prismSideSimplex P 1 ≫ rTop.ι) = _
  rw [← Category.assoc, boundary.ι_ι]
  exact prismRightSideFiller_face_zero P

theorem prismRightSideBoundary_face_one :
    boundary.ι 1 ≫ prismRightSideBoundary P =
      ((catInfinity.edgeEquiv.{u + 1} (squareCornerCat (prismTopSquare P) 1 0)
        (squareCornerCat (prismOuterSquare P) 1 1)).symm (prismRightOuterFunctor P)).val := by
  change boundary.ι 1 ≫ ((boundary 2).ι ≫ prismSideSimplex P 1 ≫ rTop.ι) = _
  rw [← Category.assoc, boundary.ι_ι]
  exact prismRightSideFiller_face_one P

/-- Endpoint data for the right triangular side of a prism. -/
theorem prismRightSideData :
    CoherentTriangleFunctorEdgeData
      (C₀ := squareCornerCat (prismTopSquare P) 1 0)
      (C₁ := squareCornerCat (prismTopSquare P) 1 1)
      (C₂ := squareCornerCat (prismOuterSquare P) 1 1)
      (f := squareRight (prismTopSquare P)) (g := prismRightBottomFunctor P)
      (h := prismRightOuterFunctor P) (prismRightSideBoundary P) := by
  apply coherentTriangleFunctorEdgeData
  · exact prismRightSideBoundary_face_two P
  · exact prismRightSideBoundary_face_zero P
  · exact prismRightSideBoundary_face_one P
  · exact prismRightSideFiller P
  · simpa using catInfinity.boundaryObj_eq _ (i := 2) (j := 0)
      (prismRightSideBoundary_face_two P)
  · have hidx : Fin.succAbove (2 : Fin 3) (1 : Fin 2) = 1 := by decide
    have h := catInfinity.boundaryObj_eq _ (i := 2) (j := 1)
      (prismRightSideBoundary_face_two P)
    rw [hidx] at h
    simpa using h
  · simpa using catInfinity.boundaryObj_eq _ (i := 1) (j := 1)
      (prismRightSideBoundary_face_one P)

/-- The coherent functor-space edge of the right triangular side of a prism. -/
@[expose] def prismRightSideCoherentEdge :
    Edge (funSpaceVertex (squareCornerCat (prismTopSquare P) 1 0)
        (squareCornerCat (prismOuterSquare P) 1 1) (prismRightOuterFunctor P))
      (funSpaceVertex (squareCornerCat (prismTopSquare P) 1 0)
        (squareCornerCat (prismOuterSquare P) 1 1)
        (squareRight (prismTopSquare P) ≫ prismRightBottomFunctor P)) :=
  coherentNerveTriangleFunctorEdge (prismRightSideBoundary P)
    (prismRightSideBoundary_face_two P) (prismRightSideBoundary_face_zero P)
    (prismRightSideBoundary_face_one P) (prismRightSideFiller P) (prismRightSideData P).hEnd
    (prismRightSideData P).hsrc (prismRightSideData P).htgt

/-- The right side coherent edge is invertible in the homotopy category. -/
theorem prismRightSideCoherentEdge_isIso :
    IsIso (homMk (prismRightSideCoherentEdge P)) :=
  isIso_homMk_coherentNerveTriangleFunctorEdge (prismRightSideBoundary P)
    (prismRightSideBoundary_face_two P) (prismRightSideBoundary_face_zero P)
    (prismRightSideBoundary_face_one P) (prismRightSideFiller P) (prismRightSideData P).hEnd
    (prismRightSideData P).hsrc (prismRightSideData P).htgt

set_option maxHeartbeats 800000 in
/-- The right side triangle comparison is the comparison of its coherent edge. -/
theorem prismRightSideComparison_eq :
    natIsoOfTwoSimplex (prismRightSideFiller P).val
        (by rw [← boundary.ι_ι_assoc, (prismRightSideFiller P).property];
            exact prismRightSideBoundary_face_two P)
        (by rw [← boundary.ι_ι_assoc, (prismRightSideFiller P).property];
            exact prismRightSideBoundary_face_zero P)
        (by rw [← boundary.ι_ι_assoc, (prismRightSideFiller P).property];
            exact prismRightSideBoundary_face_one P) =
      natIsoOfFunSpaceEdge (prismRightSideCoherentEdge P)
          (prismRightSideCoherentEdge_isIso P) ≪≫
        eqToIso (congrArg Cat.Hom.toFunctor
          (SSet.hoFunctor.map_comp (squareRight (prismTopSquare P)) (prismRightBottomFunctor P))) :=
  natIsoOfTwoSimplex_eq_natIsoOfFunSpaceEdge_of_coherent (prismRightSideBoundary P)
    (prismRightSideBoundary_face_two P) (prismRightSideBoundary_face_zero P)
    (prismRightSideBoundary_face_one P) (prismRightSideFiller P) (prismRightSideData P).hEnd
    (prismRightSideData P).hsrc (prismRightSideData P).htgt
/-- The comparison isomorphism attached to the right side coherent edge of a prism. -/
@[expose] def prismRightSideComparison :
    mapHomotopyCategory (prismRightOuterFunctor P) ≅
      mapHomotopyCategory (squareRight (prismTopSquare P) ≫ prismRightBottomFunctor P) :=
  natIsoOfFunSpaceEdge (prismRightSideCoherentEdge P) (prismRightSideCoherentEdge_isIso P)

/-- The right vertical comparison of a prism, normalized by its coherent side edge. -/
theorem prismRightComparison_eq_coherent :
    prismRightComparison P = prismRightSideComparison P ≪≫
      eqToIso (congrArg Cat.Hom.toFunctor
        (SSet.hoFunctor.map_comp (squareRight (prismTopSquare P)) (prismRightBottomFunctor P))) :=
  prismRightSideComparison_eq P
/-- The left vertical functor of the lower square, transported to the target of the upper
square's left vertical functor. -/
@[expose] def prismLeftBottomFunctor :
    squareCorner (prismTopSquare P) 0 1 ⟶ squareCorner (prismOuterSquare P) 0 1 :=
  eqToHom (congrArg vertexCarrier (squareCornerVertex_prismTopSquare_one P 0)) ≫
    squareLeft (prismBottomSquare P) ≫
      eqToHom (congrArg vertexCarrier (squareCornerVertex_prismBottomSquare_one P 0))

/-- The left vertical functor of the outer square, transported to the outer endpoints of the
composite left vertical functor. -/
@[expose] def prismLeftOuterFunctor :
    squareCorner (prismTopSquare P) 0 0 ⟶ squareCorner (prismOuterSquare P) 0 1 :=
  eqToHom (congrArg vertexCarrier (squareCornerVertex_prismOuterSquare_zero P 0)).symm ≫
    squareLeft (prismOuterSquare P)

set_option backward.isDefEq.respectTransparency false in
/-- The triangular left face of a prism compares its outer left vertical functor with the
composite of the left vertical functors of the upper and lower squares. -/
def prismLeftComparison :
    mapHomotopyCategory (prismLeftOuterFunctor P) ≅
      mapHomotopyCategory (squareLeft (prismTopSquare P)) ⋙
        mapHomotopyCategory (prismLeftBottomFunctor P) := by
  apply natIsoOfTwoSimplex (prismSideSimplex P 0 ≫ rTop.ι)
  · rw [← Category.assoc, δ_two_prismSideSimplex_left]
    exact coherentEdge_eq_symm (squareLeftEdge (prismTopSquare P) ≫ rTop.ι)
      (squareLeftEdge_src (prismTopSquare P)) (squareLeftEdge_tgt (prismTopSquare P))
  · rw [← Category.assoc, δ_zero_prismSideSimplex_left]
    have hsrc := (squareLeftEdge_src (prismBottomSquare P)).trans
      (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismTopSquare_one P 0))
    have htgt := (squareLeftEdge_tgt (prismBottomSquare P)).trans
      (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismBottomSquare_one P 0))
    have h := coherentEdge_eq_symm (squareLeftEdge (prismBottomSquare P) ≫ rTop.ι)
      hsrc htgt
    rw [h]
    congr 1
  · rw [← Category.assoc, δ_one_prismSideSimplex_left]
    have hsrc := (squareLeftEdge_src (prismOuterSquare P)).trans
      (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismOuterSquare_zero P 0))
    have h := coherentEdge_eq_symm (squareLeftEdge (prismOuterSquare P) ≫ rTop.ι)
      hsrc (squareLeftEdge_tgt (prismOuterSquare P))
    rw [h]
    congr 1
/-- The boundary of the left triangular side of a prism. -/
@[expose] def prismLeftSideBoundary :
    (∂Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
  (boundary 2).ι ≫ prismSideSimplex P 0 ≫ rTop.ι

/-- The left triangular side filler of a prism. -/
@[expose] def prismLeftSideFiller : NerveFillers (prismLeftSideBoundary P) :=
  ⟨prismSideSimplex P 0 ≫ rTop.ι, by simp [prismLeftSideBoundary]⟩

theorem prismLeftSideFiller_face_two :
    stdSimplex.δ (2 : Fin 3) ≫ (prismLeftSideFiller P).val =
      ((catInfinity.edgeEquiv.{u + 1} (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismTopSquare P) 0 1)).symm (squareLeft (prismTopSquare P))).val := by
  change stdSimplex.δ (2 : Fin 3) ≫ prismSideSimplex P 0 ≫ rTop.ι = _
  rw [← Category.assoc, δ_two_prismSideSimplex_left]
  exact coherentEdge_eq_symm (squareLeftEdge (prismTopSquare P) ≫ rTop.ι)
    (squareLeftEdge_src (prismTopSquare P)) (squareLeftEdge_tgt (prismTopSquare P))

theorem prismLeftSideFiller_face_zero :
    stdSimplex.δ (0 : Fin 3) ≫ (prismLeftSideFiller P).val =
      ((catInfinity.edgeEquiv.{u + 1} (squareCornerCat (prismTopSquare P) 0 1)
        (squareCornerCat (prismOuterSquare P) 0 1)).symm (prismLeftBottomFunctor P)).val := by
  change stdSimplex.δ (0 : Fin 3) ≫ prismSideSimplex P 0 ≫ rTop.ι = _
  rw [← Category.assoc, δ_zero_prismSideSimplex_left]
  have hsrc := (squareLeftEdge_src (prismBottomSquare P)).trans
    (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismTopSquare_one P 0))
  have htgt := (squareLeftEdge_tgt (prismBottomSquare P)).trans
    (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismBottomSquare_one P 0))
  have h := coherentEdge_eq_symm (squareLeftEdge (prismBottomSquare P) ≫ rTop.ι) hsrc htgt
  rw [h]
  congr 1

theorem prismLeftSideFiller_face_one :
    stdSimplex.δ (1 : Fin 3) ≫ (prismLeftSideFiller P).val =
      ((catInfinity.edgeEquiv.{u + 1} (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 0 1)).symm (prismLeftOuterFunctor P)).val := by
  change stdSimplex.δ (1 : Fin 3) ≫ prismSideSimplex P 0 ≫ rTop.ι = _
  rw [← Category.assoc, δ_one_prismSideSimplex_left]
  have hsrc := (squareLeftEdge_src (prismOuterSquare P)).trans
    (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismOuterSquare_zero P 0))
  have h := coherentEdge_eq_symm (squareLeftEdge (prismOuterSquare P) ≫ rTop.ι)
    hsrc (squareLeftEdge_tgt (prismOuterSquare P))
  rw [h]
  congr 1

theorem prismLeftSideBoundary_face_two :
    boundary.ι 2 ≫ prismLeftSideBoundary P =
      ((catInfinity.edgeEquiv.{u + 1} (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismTopSquare P) 0 1)).symm (squareLeft (prismTopSquare P))).val := by
  change boundary.ι 2 ≫ ((boundary 2).ι ≫ prismSideSimplex P 0 ≫ rTop.ι) = _
  rw [← Category.assoc, boundary.ι_ι]
  exact prismLeftSideFiller_face_two P

theorem prismLeftSideBoundary_face_zero :
    boundary.ι 0 ≫ prismLeftSideBoundary P =
      ((catInfinity.edgeEquiv.{u + 1} (squareCornerCat (prismTopSquare P) 0 1)
        (squareCornerCat (prismOuterSquare P) 0 1)).symm (prismLeftBottomFunctor P)).val := by
  change boundary.ι 0 ≫ ((boundary 2).ι ≫ prismSideSimplex P 0 ≫ rTop.ι) = _
  rw [← Category.assoc, boundary.ι_ι]
  exact prismLeftSideFiller_face_zero P

theorem prismLeftSideBoundary_face_one :
    boundary.ι 1 ≫ prismLeftSideBoundary P =
      ((catInfinity.edgeEquiv.{u + 1} (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 0 1)).symm (prismLeftOuterFunctor P)).val := by
  change boundary.ι 1 ≫ ((boundary 2).ι ≫ prismSideSimplex P 0 ≫ rTop.ι) = _
  rw [← Category.assoc, boundary.ι_ι]
  exact prismLeftSideFiller_face_one P

/-- Endpoint data for the left triangular side of a prism. -/
theorem prismLeftSideData :
    CoherentTriangleFunctorEdgeData
      (C₀ := squareCornerCat (prismTopSquare P) 0 0)
      (C₁ := squareCornerCat (prismTopSquare P) 0 1)
      (C₂ := squareCornerCat (prismOuterSquare P) 0 1)
      (f := squareLeft (prismTopSquare P)) (g := prismLeftBottomFunctor P)
      (h := prismLeftOuterFunctor P) (prismLeftSideBoundary P) := by
  apply coherentTriangleFunctorEdgeData
  · exact prismLeftSideBoundary_face_two P
  · exact prismLeftSideBoundary_face_zero P
  · exact prismLeftSideBoundary_face_one P
  · exact prismLeftSideFiller P
  · simpa using catInfinity.boundaryObj_eq _ (i := 2) (j := 0)
      (prismLeftSideBoundary_face_two P)
  · have hidx : Fin.succAbove (2 : Fin 3) (1 : Fin 2) = 1 := by decide
    have h := catInfinity.boundaryObj_eq _ (i := 2) (j := 1)
      (prismLeftSideBoundary_face_two P)
    rw [hidx] at h
    simpa using h
  · simpa using catInfinity.boundaryObj_eq _ (i := 1) (j := 1)
      (prismLeftSideBoundary_face_one P)

/-- The coherent functor-space edge of the left triangular side of a prism. -/
@[expose] def prismLeftSideCoherentEdge :
    Edge (funSpaceVertex (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 0 1) (prismLeftOuterFunctor P))
      (funSpaceVertex (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 0 1)
        (squareLeft (prismTopSquare P) ≫ prismLeftBottomFunctor P)) :=
  coherentNerveTriangleFunctorEdge (prismLeftSideBoundary P)
    (prismLeftSideBoundary_face_two P) (prismLeftSideBoundary_face_zero P)
    (prismLeftSideBoundary_face_one P) (prismLeftSideFiller P) (prismLeftSideData P).hEnd
    (prismLeftSideData P).hsrc (prismLeftSideData P).htgt

/-- The left side coherent edge is invertible in the homotopy category. -/
theorem prismLeftSideCoherentEdge_isIso :
    IsIso (homMk (prismLeftSideCoherentEdge P)) :=
  isIso_homMk_coherentNerveTriangleFunctorEdge (prismLeftSideBoundary P)
    (prismLeftSideBoundary_face_two P) (prismLeftSideBoundary_face_zero P)
    (prismLeftSideBoundary_face_one P) (prismLeftSideFiller P) (prismLeftSideData P).hEnd
    (prismLeftSideData P).hsrc (prismLeftSideData P).htgt

set_option maxHeartbeats 800000 in
/-- The left side triangle comparison is the comparison of its coherent edge. -/
theorem prismLeftSideComparison_eq :
    natIsoOfTwoSimplex (prismLeftSideFiller P).val
        (by rw [← boundary.ι_ι_assoc, (prismLeftSideFiller P).property];
            exact prismLeftSideBoundary_face_two P)
        (by rw [← boundary.ι_ι_assoc, (prismLeftSideFiller P).property];
            exact prismLeftSideBoundary_face_zero P)
        (by rw [← boundary.ι_ι_assoc, (prismLeftSideFiller P).property];
            exact prismLeftSideBoundary_face_one P) =
      natIsoOfFunSpaceEdge (prismLeftSideCoherentEdge P)
          (prismLeftSideCoherentEdge_isIso P) ≪≫
        eqToIso (congrArg Cat.Hom.toFunctor
          (SSet.hoFunctor.map_comp (squareLeft (prismTopSquare P)) (prismLeftBottomFunctor P))) :=
  natIsoOfTwoSimplex_eq_natIsoOfFunSpaceEdge_of_coherent (prismLeftSideBoundary P)
    (prismLeftSideBoundary_face_two P) (prismLeftSideBoundary_face_zero P)
    (prismLeftSideBoundary_face_one P) (prismLeftSideFiller P) (prismLeftSideData P).hEnd
    (prismLeftSideData P).hsrc (prismLeftSideData P).htgt
/-- The comparison isomorphism attached to the left side coherent edge of a prism. -/
@[expose] def prismLeftSideComparison :
    mapHomotopyCategory (prismLeftOuterFunctor P) ≅
      mapHomotopyCategory (squareLeft (prismTopSquare P) ≫ prismLeftBottomFunctor P) :=
  natIsoOfFunSpaceEdge (prismLeftSideCoherentEdge P) (prismLeftSideCoherentEdge_isIso P)

/-- The left vertical comparison of a prism, normalized by its coherent side edge. -/
theorem prismLeftComparison_eq_coherent :
    prismLeftComparison P = prismLeftSideComparison P ≪≫
      eqToIso (congrArg Cat.Hom.toFunctor
        (SSet.hoFunctor.map_comp (squareLeft (prismTopSquare P)) (prismLeftBottomFunctor P))) :=
  prismLeftSideComparison_eq P
/-- The large-category tetrahedron of a prism at step `k`. -/
@[expose] def prismTetrahedronLarge (k : Fin 3) :
    (Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
  prismTetrahedronSimplex k ≫ P ≫ rTop.ι

theorem δ_three_prismTetrahedronLarge_zero :
    stdSimplex.δ (3 : Fin 4) ≫ prismTetrahedronLarge P 0 =
      (squareUpperFiller (prismTopSquare P)).val := by
  unfold prismTetrahedronLarge
  rw [← Category.assoc, δ_three_prismTetrahedronSimplex_zero]
  rfl

theorem δ_two_prismTetrahedronLarge_zero :
    stdSimplex.δ (2 : Fin 4) ≫ prismTetrahedronLarge P 0 =
      (squareUpperFiller (prismOuterSquare P)).val := by
  unfold prismTetrahedronLarge
  rw [← Category.assoc, δ_two_prismTetrahedronSimplex_zero]
  rfl

theorem δ_zero_prismTetrahedronLarge_zero :
    stdSimplex.δ (0 : Fin 4) ≫ prismTetrahedronLarge P 0 =
      (prismRightSideFiller P).val := by
  unfold prismTetrahedronLarge
  rw [← Category.assoc, δ_zero_prismTetrahedronSimplex_zero]
  rfl

theorem δ_one_prismTetrahedronLarge_zero_eq_one :
    stdSimplex.δ (1 : Fin 4) ≫ prismTetrahedronLarge P 0 =
      stdSimplex.δ (1 : Fin 4) ≫ prismTetrahedronLarge P 1 := by
  unfold prismTetrahedronLarge
  rw [← Category.assoc, ← Category.assoc, δ_one_prismTetrahedronSimplex_zero_eq_one]
  simp only [Category.assoc]

theorem δ_two_prismTetrahedronLarge_one_eq_two :
    stdSimplex.δ (2 : Fin 4) ≫ prismTetrahedronLarge P 1 =
      stdSimplex.δ (2 : Fin 4) ≫ prismTetrahedronLarge P 2 := by
  unfold prismTetrahedronLarge
  rw [← Category.assoc, ← Category.assoc, δ_two_prismTetrahedronSimplex_one_eq_two]
  simp only [Category.assoc]

theorem δ_three_prismTetrahedronLarge_one :
    stdSimplex.δ (3 : Fin 4) ≫ prismTetrahedronLarge P 1 =
      (squareLowerFiller (prismTopSquare P)).val := by
  unfold prismTetrahedronLarge
  rw [← Category.assoc, δ_three_prismTetrahedronSimplex_one]
  rfl

theorem δ_zero_prismTetrahedronLarge_one :
    stdSimplex.δ (0 : Fin 4) ≫ prismTetrahedronLarge P 1 =
      (squareUpperFiller (prismBottomSquare P)).val := by
  unfold prismTetrahedronLarge
  rw [← Category.assoc, δ_zero_prismTetrahedronSimplex_one]
  rfl

theorem δ_three_prismTetrahedronLarge_two :
    stdSimplex.δ (3 : Fin 4) ≫ prismTetrahedronLarge P 2 =
      (prismLeftSideFiller P).val := by
  unfold prismTetrahedronLarge
  rw [← Category.assoc, δ_three_prismTetrahedronSimplex_two]
  rfl

theorem δ_one_prismTetrahedronLarge_two :
    stdSimplex.δ (1 : Fin 4) ≫ prismTetrahedronLarge P 2 =
      (squareLowerFiller (prismOuterSquare P)).val := by
  unfold prismTetrahedronLarge
  rw [← Category.assoc, δ_one_prismTetrahedronSimplex_two]
  rfl

theorem δ_zero_prismTetrahedronLarge_two :
    stdSimplex.δ (0 : Fin 4) ≫ prismTetrahedronLarge P 2 =
      (squareLowerFiller (prismBottomSquare P)).val := by
  unfold prismTetrahedronLarge
  rw [← Category.assoc, δ_zero_prismTetrahedronSimplex_two]
  rfl
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first side of the first prism tetrahedron maps to the coherent edge of the outer square's
upper triangle. -/
theorem prismTetrahedron_zero_side_one_zero :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 0
    let t := squareUpperFiller (prismOuterSquare P)
    let data := squareUpperTriangleData (prismOuterSquare P)
    let hx : tetraVertex B ((2 : Fin 4).succAbove 0) = squareCornerCat (prismOuterSquare P) 0 0 :=
      tetraVertex_eq_of_boundaryObj_face B 2 0 (by
        have hb : (boundary 2).ι ≫ boundary.ι 2 ≫ B =
            squareUpperBoundary (prismOuterSquare P) := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 2) (boundary 3).ι
            (prismTetrahedronLarge P 0), boundary.ι_ι]
          rw [δ_two_prismTetrahedronLarge_zero]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 2) (j := 0)
          (squareUpperBoundary_face_two (prismOuterSquare P)))
    let hy : tetraVertex B ((2 : Fin 4).succAbove 2) = squareCornerCat (prismOuterSquare P) 1 1 :=
      tetraVertex_eq_of_boundaryObj_face B 2 2 (by
        have hb : (boundary 2).ι ≫ boundary.ι 2 ≫ B =
            squareUpperBoundary (prismOuterSquare P) := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 2) (boundary 3).ι
            (prismTetrahedronLarge P 0), boundary.ι_ι]
          rw [δ_two_prismTetrahedronLarge_zero]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 0) (j := 1)
          (squareUpperBoundary_face_zero (prismOuterSquare P)))

    (coherentNerveTetrahedronSide B 1 0 ≫
        eqToHom (congrArg₂ (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hy)) ≫
      catInfinity.homInclusion (squareCornerCat (prismOuterSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 1 1) =
    SSet.yonedaEquiv.symm
      (coherentNerveTriangleFunctorEdge (squareUpperBoundary (prismOuterSquare P))
        (squareUpperBoundary_face_two (prismOuterSquare P))
        (squareUpperBoundary_face_zero (prismOuterSquare P))
        (squareUpperBoundary_face_one (prismOuterSquare P)) t data.hEnd data.hsrc data.htgt).edge := by
  dsimp only
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 0
  let t := squareUpperFiller (prismOuterSquare P)
  let data := squareUpperTriangleData (prismOuterSquare P)
  let hx : tetraVertex B ((2 : Fin 4).succAbove 0) = squareCornerCat (prismOuterSquare P) 0 0 := by
    apply tetraVertex_eq_of_boundaryObj_face
    have hb : (boundary 2).ι ≫ boundary.ι 2 ≫ B =
        squareUpperBoundary (prismOuterSquare P) := by
      dsimp only [B]
      rw [← Category.assoc (boundary.ι 2) (boundary 3).ι
        (prismTetrahedronLarge P 0), boundary.ι_ι]
      rw [δ_two_prismTetrahedronLarge_zero]
      rfl
    rw [hb]
    exact catInfinity.boundaryObj_eq _ (i := 2) (j := 0)
      (squareUpperBoundary_face_two (prismOuterSquare P))
  let hy : tetraVertex B ((2 : Fin 4).succAbove 2) = squareCornerCat (prismOuterSquare P) 1 1 := by
    apply tetraVertex_eq_of_boundaryObj_face
    have hb : (boundary 2).ι ≫ boundary.ι 2 ≫ B =
        squareUpperBoundary (prismOuterSquare P) := by
      dsimp only [B]
      rw [← Category.assoc (boundary.ι 2) (boundary 3).ι
        (prismTetrahedronLarge P 0), boundary.ι_ι]
      rw [δ_two_prismTetrahedronLarge_zero]
      rfl
    rw [hb]
    exact catInfinity.boundaryObj_eq _ (i := 0) (j := 1)
      (squareUpperBoundary_face_zero (prismOuterSquare P))
  let ha := (coherentNerveTriangleEndpoint_data (squareUpperBoundary (prismOuterSquare P)) data).1
  let hc := (coherentNerveTriangleEndpoint_data (squareUpperBoundary (prismOuterSquare P)) data).2
  let ht : boundary.ι 2 ≫ B = t.val := by
    dsimp only [B, t]
    rw [← Category.assoc, boundary.ι_ι]
    exact δ_two_prismTetrahedronLarge_zero P
  let ht : boundary.ι 2 ≫ B = t.val := by
    dsimp only [B, t]
    rw [← Category.assoc, boundary.ι_ι]
    exact δ_two_prismTetrahedronLarge_zero P
  change (coherentNerveTetrahedronSide B 1 0 ≫
      eqToHom (congrArg₂ (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hy)) ≫
      catInfinity.homInclusion (squareCornerCat (prismOuterSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 1 1) =
    SSet.yonedaEquiv.symm
      (coherentNerveTriangleFunctorEdge (squareUpperBoundary (prismOuterSquare P))
        (squareUpperBoundary_face_two (prismOuterSquare P))
        (squareUpperBoundary_face_zero (prismOuterSquare P))
        (squareUpperBoundary_face_one (prismOuterSquare P)) t data.hEnd data.hsrc data.htgt).edge
  rw [coherentNerveTetrahedronSide_one_zero_eq]
  have hpath := tetraTrianglePath_to_edge_at _ 2 t ht hx hy data.hEnd ha hc
  rw [hpath,
    coherentNerveTriangleFunctorEdge_eq_edgeMapAt (squareUpperBoundary (prismOuterSquare P))
      (squareUpperBoundary_face_two (prismOuterSquare P))
      (squareUpperBoundary_face_zero (prismOuterSquare P))
      (squareUpperBoundary_face_one (prismOuterSquare P)) t data]
  apply SSet.yonedaEquiv.injective
  rfl
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first side of the last prism tetrahedron maps to the coherent edge of the outer square's
lower triangle. -/
theorem prismTetrahedron_two_side_zero_zero :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 2
    let t := squareLowerFiller (prismOuterSquare P)
    let data := squareLowerTriangleData (prismOuterSquare P)
    let hx : tetraVertex B ((1 : Fin 4).succAbove 0) = squareCornerCat (prismOuterSquare P) 0 0 :=
      tetraVertex_eq_of_boundaryObj_face B 1 0 (by
        have hb : (boundary 2).ι ≫ boundary.ι 1 ≫ B =
            squareLowerBoundary (prismOuterSquare P) := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 1) (boundary 3).ι
            (prismTetrahedronLarge P 2), boundary.ι_ι]
          rw [δ_one_prismTetrahedronLarge_two]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 2) (j := 0)
          (squareLowerBoundary_face_two (prismOuterSquare P)))
    let hy : tetraVertex B ((1 : Fin 4).succAbove 2) = squareCornerCat (prismOuterSquare P) 1 1 :=
      tetraVertex_eq_of_boundaryObj_face B 1 2 (by
        have hb : (boundary 2).ι ≫ boundary.ι 1 ≫ B =
            squareLowerBoundary (prismOuterSquare P) := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 1) (boundary 3).ι
            (prismTetrahedronLarge P 2), boundary.ι_ι]
          rw [δ_one_prismTetrahedronLarge_two]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 0) (j := 1)
          (squareLowerBoundary_face_zero (prismOuterSquare P)))

    (coherentNerveTetrahedronSide B 0 0 ≫
        eqToHom (congrArg₂ (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hy)) ≫
      catInfinity.homInclusion (squareCornerCat (prismOuterSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 1 1) =
    SSet.yonedaEquiv.symm
      (coherentNerveTriangleFunctorEdge (squareLowerBoundary (prismOuterSquare P))
        (squareLowerBoundary_face_two (prismOuterSquare P))
        (squareLowerBoundary_face_zero (prismOuterSquare P))
        (squareLowerBoundary_face_one (prismOuterSquare P)) t data.hEnd data.hsrc data.htgt).edge := by
  dsimp only
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 2
  let t := squareLowerFiller (prismOuterSquare P)
  let data := squareLowerTriangleData (prismOuterSquare P)
  let hx : tetraVertex B ((1 : Fin 4).succAbove 0) = squareCornerCat (prismOuterSquare P) 0 0 := by
    apply tetraVertex_eq_of_boundaryObj_face
    have hb : (boundary 2).ι ≫ boundary.ι 1 ≫ B =
        squareLowerBoundary (prismOuterSquare P) := by
      dsimp only [B]
      rw [← Category.assoc (boundary.ι 1) (boundary 3).ι
        (prismTetrahedronLarge P 2), boundary.ι_ι]
      rw [δ_one_prismTetrahedronLarge_two]
      rfl
    rw [hb]
    exact catInfinity.boundaryObj_eq _ (i := 2) (j := 0)
      (squareLowerBoundary_face_two (prismOuterSquare P))
  let hy : tetraVertex B ((1 : Fin 4).succAbove 2) = squareCornerCat (prismOuterSquare P) 1 1 := by
    apply tetraVertex_eq_of_boundaryObj_face
    have hb : (boundary 2).ι ≫ boundary.ι 1 ≫ B =
        squareLowerBoundary (prismOuterSquare P) := by
      dsimp only [B]
      rw [← Category.assoc (boundary.ι 1) (boundary 3).ι
        (prismTetrahedronLarge P 2), boundary.ι_ι]
      rw [δ_one_prismTetrahedronLarge_two]
      rfl
    rw [hb]
    exact catInfinity.boundaryObj_eq _ (i := 0) (j := 1)
      (squareLowerBoundary_face_zero (prismOuterSquare P))
  let ha := (coherentNerveTriangleEndpoint_data (squareLowerBoundary (prismOuterSquare P)) data).1
  let hc := (coherentNerveTriangleEndpoint_data (squareLowerBoundary (prismOuterSquare P)) data).2
  let ht : boundary.ι 1 ≫ B = t.val := by
    dsimp only [B, t]
    rw [← Category.assoc, boundary.ι_ι]
    exact δ_one_prismTetrahedronLarge_two P
  let ht : boundary.ι 1 ≫ B = t.val := by
    dsimp only [B, t]
    rw [← Category.assoc, boundary.ι_ι]
    exact δ_one_prismTetrahedronLarge_two P
  change (coherentNerveTetrahedronSide B 0 0 ≫
      eqToHom (congrArg₂ (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hy)) ≫
      catInfinity.homInclusion (squareCornerCat (prismOuterSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 1 1) =
    SSet.yonedaEquiv.symm
      (coherentNerveTriangleFunctorEdge (squareLowerBoundary (prismOuterSquare P))
        (squareLowerBoundary_face_two (prismOuterSquare P))
        (squareLowerBoundary_face_zero (prismOuterSquare P))
        (squareLowerBoundary_face_one (prismOuterSquare P)) t data.hEnd data.hsrc data.htgt).edge
  rw [coherentNerveTetrahedronSide_zero_zero_eq]
  have hpath := tetraTrianglePath_to_edge_at _ 1 t ht hx hy data.hEnd ha hc
  rw [hpath,
    coherentNerveTriangleFunctorEdge_eq_edgeMapAt (squareLowerBoundary (prismOuterSquare P))
      (squareLowerBoundary_face_two (prismOuterSquare P))
      (squareLowerBoundary_face_zero (prismOuterSquare P))
      (squareLowerBoundary_face_one (prismOuterSquare P)) t data]
  apply SSet.yonedaEquiv.injective
  rfl
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The precomposition side of the first prism tetrahedron maps to the coherent edge of the
right triangular side. -/
theorem prismTetrahedron_zero_side_zero_one :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 0
    let _t := prismRightSideFiller P
    let _data := prismRightSideData P
    let hx : tetraVertex B 0 = squareCornerCat (prismTopSquare P) 0 0 :=
      tetraVertex_eq_of_boundaryObj_face (C := squareCornerCat (prismTopSquare P) 0 0) B 3 0 (by
        have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
            squareUpperBoundary (prismTopSquare P) := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
            (prismTetrahedronLarge P 0), boundary.ι_ι]
          rw [δ_three_prismTetrahedronLarge_zero P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 2) (j := 0)
          (C := squareCornerCat (prismTopSquare P) 0 0)
          (D := squareCornerCat (prismTopSquare P) 1 0)
          (squareUpperBoundary_face_two (prismTopSquare P)))
    let _hy : tetraVertex B 1 = squareCornerCat (prismTopSquare P) 1 0 :=
      tetraVertex_eq_of_boundaryObj_face (C := squareCornerCat (prismTopSquare P) 1 0) B 3 1 (by
        have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
            squareUpperBoundary (prismTopSquare P) := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
            (prismTetrahedronLarge P 0), boundary.ι_ι]
          rw [δ_three_prismTetrahedronLarge_zero P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 2) (j := 1)
          (C := squareCornerCat (prismTopSquare P) 0 0)
          (D := squareCornerCat (prismTopSquare P) 1 0)
          (squareUpperBoundary_face_two (prismTopSquare P)))
    let hz : tetraVertex B 3 = squareCornerCat (prismOuterSquare P) 1 1 :=
      tetraVertex_eq_of_boundaryObj_face (C := squareCornerCat (prismOuterSquare P) 1 1) B 0 2 (by
        have hb : (boundary 2).ι ≫ boundary.ι 0 ≫ B = prismRightSideBoundary P := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 0) (boundary 3).ι
            (prismTetrahedronLarge P 0), boundary.ι_ι]
          rw [δ_zero_prismTetrahedronLarge_zero P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 1) (j := 1)
          (C := squareCornerCat (prismTopSquare P) 1 0)
          (D := squareCornerCat (prismOuterSquare P) 1 1)
          (prismRightSideBoundary_face_one P))
    (coherentNerveTetrahedronSide B 0 1 ≫
        eqToHom (congrArg₂ (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hz)) ≫
      catInfinity.homInclusion (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 1 1) =
    SSet.yonedaEquiv.symm (funSpacePrecomposeEdge (squareTop (prismTopSquare P))
      (prismRightSideCoherentEdge P)).edge := by
  dsimp only
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 0
  let t := prismRightSideFiller P
  let data := prismRightSideData P
  let hx : tetraVertex B 0 = squareCornerCat (prismTopSquare P) 0 0 := by
    have h := tetraVertex_eq_of_boundaryObj_face
      (C := squareCornerCat (prismTopSquare P) 0 0) B 3 0 (by
        have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
            squareUpperBoundary (prismTopSquare P) := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
            (prismTetrahedronLarge P 0), boundary.ι_ι]
          rw [δ_three_prismTetrahedronLarge_zero P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 2) (j := 0)
          (C := squareCornerCat (prismTopSquare P) 0 0)
          (D := squareCornerCat (prismTopSquare P) 1 0)
          (squareUpperBoundary_face_two (prismTopSquare P)))
    simpa using h
  let hy : tetraVertex B 1 = squareCornerCat (prismTopSquare P) 1 0 := by
    have h := tetraVertex_eq_of_boundaryObj_face
      (C := squareCornerCat (prismTopSquare P) 1 0) B 3 1 (by
        have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
            squareUpperBoundary (prismTopSquare P) := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
            (prismTetrahedronLarge P 0), boundary.ι_ι]
          rw [δ_three_prismTetrahedronLarge_zero P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 2) (j := 1)
          (C := squareCornerCat (prismTopSquare P) 0 0)
          (D := squareCornerCat (prismTopSquare P) 1 0)
          (squareUpperBoundary_face_two (prismTopSquare P)))
    rw [show (3 : Fin 4).succAbove 1 = 1 by decide] at h
    exact h
  let hz : tetraVertex B 3 = squareCornerCat (prismOuterSquare P) 1 1 := by
    have h := tetraVertex_eq_of_boundaryObj_face
      (C := squareCornerCat (prismOuterSquare P) 1 1) B 0 2 (by
        have hb : (boundary 2).ι ≫ boundary.ι 0 ≫ B = prismRightSideBoundary P := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 0) (boundary 3).ι
            (prismTetrahedronLarge P 0), boundary.ι_ι]
          rw [δ_zero_prismTetrahedronLarge_zero P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 1) (j := 1)
          (C := squareCornerCat (prismTopSquare P) 1 0)
          (D := squareCornerCat (prismOuterSquare P) 1 1)
          (prismRightSideBoundary_face_one P))
    simpa using h
  let ht : boundary.ι 0 ≫ B = t.val := by
    dsimp only [B, t]
    rw [← Category.assoc, boundary.ι_ι]
    exact δ_zero_prismTetrahedronLarge_zero P
  let ce := (catInfinity.edgeEquiv.{u + 1}
    (squareCornerCat (prismTopSquare P) 0 0) (squareCornerCat (prismTopSquare P) 1 0)).symm
      (squareTop (prismTopSquare P))
  let he : stdSimplex.δ (2 : Fin 3) ≫ boundary.ι 3 ≫ B =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv ce.val) := by
    have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
        squareUpperBoundary (prismTopSquare P) := by
        dsimp only [B]
        rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
          (prismTetrahedronLarge P 0), boundary.ι_ι]
        rw [δ_three_prismTetrahedronLarge_zero P]
        rfl
    rw [← boundary.ι_ι (n := 1) (i := (2 : Fin 3))]
    simp only [Category.assoc]
    rw [hb, squareUpperBoundary_face_two]
    exact (Equiv.symm_apply_apply _ _).symm
  rw [coherentNerveTetrahedronSide_zero_one_eq]
  unfold prismRightSideCoherentEdge
  exact tetraSidePrecomposePath_to_funSpacePrecomposeEdge
    B (prismRightSideBoundary P) t ht hx hy hz data
    (prismRightSideBoundary_face_two P) (prismRightSideBoundary_face_zero P)
    (prismRightSideBoundary_face_one P) (squareTop (prismTopSquare P)) he

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The postcomposition side of the first prism tetrahedron maps to the postcomposition of the
coherent edge of the top square's upper triangle. -/
theorem prismTetrahedron_zero_side_one_one :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 0
    let hx : tetraVertex B 0 = squareCornerCat (prismTopSquare P) 0 0 :=
      tetraVertex_eq_of_boundaryObj_face
        (C := squareCornerCat (prismTopSquare P) 0 0) B 3 0 (by
          have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
              squareUpperBoundary (prismTopSquare P) := by
            dsimp only [B]
            rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
              (prismTetrahedronLarge P 0), boundary.ι_ι]
            rw [δ_three_prismTetrahedronLarge_zero P]
            rfl
          rw [hb]
          exact catInfinity.boundaryObj_eq _ (i := 2) (j := 0)
            (C := squareCornerCat (prismTopSquare P) 0 0)
            (D := squareCornerCat (prismTopSquare P) 1 0)
            (squareUpperBoundary_face_two (prismTopSquare P)))
    let _hy : tetraVertex B 2 = squareCornerCat (prismTopSquare P) 1 1 :=
      tetraVertex_eq_of_boundaryObj_face
        (C := squareCornerCat (prismTopSquare P) 1 1) B 3 2 (by
          have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
              squareUpperBoundary (prismTopSquare P) := by
            dsimp only [B]
            rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
              (prismTetrahedronLarge P 0), boundary.ι_ι]
            rw [δ_three_prismTetrahedronLarge_zero P]
            rfl
          rw [hb]
          exact catInfinity.boundaryObj_eq _ (i := 0) (j := 1)
            (C := squareCornerCat (prismTopSquare P) 1 0)
            (D := squareCornerCat (prismTopSquare P) 1 1)
            (squareUpperBoundary_face_zero (prismTopSquare P)))
    let hz : tetraVertex B 3 = squareCornerCat (prismOuterSquare P) 1 1 :=
      tetraVertex_eq_of_boundaryObj_face
        (C := squareCornerCat (prismOuterSquare P) 1 1) B 0 2 (by
          have hb : (boundary 2).ι ≫ boundary.ι 0 ≫ B = prismRightSideBoundary P := by
            dsimp only [B]
            rw [← Category.assoc (boundary.ι 0) (boundary 3).ι
              (prismTetrahedronLarge P 0), boundary.ι_ι]
            rw [δ_zero_prismTetrahedronLarge_zero P]
            rfl
          rw [hb]
          exact catInfinity.boundaryObj_eq _ (i := 1) (j := 1)
            (C := squareCornerCat (prismTopSquare P) 1 0)
            (D := squareCornerCat (prismOuterSquare P) 1 1)
            (prismRightSideBoundary_face_one P))
    (coherentNerveTetrahedronSide B 1 1 ≫
        eqToHom (congrArg₂ (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hz)) ≫
      catInfinity.homInclusion (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 1 1) =
    SSet.yonedaEquiv.symm (funSpacePostcomposeEdge (prismRightBottomFunctor P)
      (squareUpperCoherentEdge (prismTopSquare P))).edge := by
  dsimp only
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 0
  let t := squareUpperFiller (prismTopSquare P)
  let data := squareUpperTriangleData (prismTopSquare P)
  let hx : tetraVertex B 0 = squareCornerCat (prismTopSquare P) 0 0 := by
    have h := tetraVertex_eq_of_boundaryObj_face
      (C := squareCornerCat (prismTopSquare P) 0 0) B 3 0 (by
        have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
            squareUpperBoundary (prismTopSquare P) := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
            (prismTetrahedronLarge P 0), boundary.ι_ι]
          rw [δ_three_prismTetrahedronLarge_zero P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 2) (j := 0)
          (C := squareCornerCat (prismTopSquare P) 0 0)
          (D := squareCornerCat (prismTopSquare P) 1 0)
          (squareUpperBoundary_face_two (prismTopSquare P)))
    simpa using h
  let hy : tetraVertex B 2 = squareCornerCat (prismTopSquare P) 1 1 := by
    have h := tetraVertex_eq_of_boundaryObj_face
      (C := squareCornerCat (prismTopSquare P) 1 1) B 3 2 (by
        have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
            squareUpperBoundary (prismTopSquare P) := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
            (prismTetrahedronLarge P 0), boundary.ι_ι]
          rw [δ_three_prismTetrahedronLarge_zero P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 0) (j := 1)
          (C := squareCornerCat (prismTopSquare P) 1 0)
          (D := squareCornerCat (prismTopSquare P) 1 1)
          (squareUpperBoundary_face_zero (prismTopSquare P)))
    rw [show (3 : Fin 4).succAbove 2 = 2 by decide] at h
    exact h
  let hz : tetraVertex B 3 = squareCornerCat (prismOuterSquare P) 1 1 := by
    have h := tetraVertex_eq_of_boundaryObj_face
      (C := squareCornerCat (prismOuterSquare P) 1 1) B 0 2 (by
        have hb : (boundary 2).ι ≫ boundary.ι 0 ≫ B = prismRightSideBoundary P := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 0) (boundary 3).ι
            (prismTetrahedronLarge P 0), boundary.ι_ι]
          rw [δ_zero_prismTetrahedronLarge_zero P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 1) (j := 1)
          (C := squareCornerCat (prismTopSquare P) 1 0)
          (D := squareCornerCat (prismOuterSquare P) 1 1)
          (prismRightSideBoundary_face_one P))
    simpa using h
  let ht : boundary.ι 3 ≫ B = t.val := by
    dsimp only [B, t]
    rw [← Category.assoc, boundary.ι_ι]
    exact δ_three_prismTetrahedronLarge_zero P
  let ce := (catInfinity.edgeEquiv.{u + 1}
    (squareCornerCat (prismTopSquare P) 1 1) (squareCornerCat (prismOuterSquare P) 1 1)).symm
      (prismRightBottomFunctor P)
  let he : stdSimplex.δ (0 : Fin 3) ≫ boundary.ι 0 ≫ B =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv ce.val) := by
    have hb : (boundary 2).ι ≫ boundary.ι 0 ≫ B = prismRightSideBoundary P := by
      dsimp only [B]
      rw [← Category.assoc (boundary.ι 0) (boundary 3).ι
        (prismTetrahedronLarge P 0), boundary.ι_ι]
      rw [δ_zero_prismTetrahedronLarge_zero P]
      rfl
    rw [← boundary.ι_ι (n := 1) (i := (0 : Fin 3))]
    simp only [Category.assoc]
    rw [hb, prismRightSideBoundary_face_zero]
    exact (Equiv.symm_apply_apply _ _).symm
  rw [coherentNerveTetrahedronSide_one_one_eq]
  unfold squareUpperCoherentEdge
  exact tetraSidePostcomposePath_to_funSpacePostcomposeEdge
    B (squareUpperBoundary (prismTopSquare P)) t ht hx hy hz data
    (squareUpperBoundary_face_two (prismTopSquare P))
    (squareUpperBoundary_face_zero (prismTopSquare P))
    (squareUpperBoundary_face_one (prismTopSquare P)) (prismRightBottomFunctor P) he

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The precomposition side of the second prism tetrahedron maps to the precomposition of the
bottom square's upper coherent edge. -/
theorem prismTetrahedron_one_side_zero_one :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 1
    let hx : tetraVertex B 0 = squareCornerCat (prismTopSquare P) 0 0 :=
      tetraVertex_eq_of_boundaryObj_face
        (C := squareCornerCat (prismTopSquare P) 0 0) B 3 0 (by
          have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
              squareLowerBoundary (prismTopSquare P) := by
            dsimp only [B]
            rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
              (prismTetrahedronLarge P 1), boundary.ι_ι]
            rw [δ_three_prismTetrahedronLarge_one P]
            rfl
          rw [hb]
          exact catInfinity.boundaryObj_eq _ (i := 2) (j := 0)
            (C := squareCornerCat (prismTopSquare P) 0 0)
            (D := squareCornerCat (prismTopSquare P) 0 1)
            (squareLowerBoundary_face_two (prismTopSquare P)))
    let _hy : tetraVertex B 1 = squareCornerCat (prismTopSquare P) 0 1 :=
      tetraVertex_eq_of_boundaryObj_face
        (C := squareCornerCat (prismTopSquare P) 0 1) B 3 1 (by
          have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
              squareLowerBoundary (prismTopSquare P) := by
            dsimp only [B]
            rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
              (prismTetrahedronLarge P 1), boundary.ι_ι]
            rw [δ_three_prismTetrahedronLarge_one P]
            rfl
          rw [hb]
          exact catInfinity.boundaryObj_eq _ (i := 2) (j := 1)
            (C := squareCornerCat (prismTopSquare P) 0 0)
            (D := squareCornerCat (prismTopSquare P) 0 1)
            (squareLowerBoundary_face_two (prismTopSquare P)))
    let hz : tetraVertex B 3 = squareCornerCat (prismBottomSquare P) 1 1 :=
      tetraVertex_eq_of_boundaryObj_face
        (C := squareCornerCat (prismBottomSquare P) 1 1) B 0 2 (by
          have hb : (boundary 2).ι ≫ boundary.ι 0 ≫ B =
              squareUpperBoundary (prismBottomSquare P) := by
            dsimp only [B]
            rw [← Category.assoc (boundary.ι 0) (boundary 3).ι
              (prismTetrahedronLarge P 1), boundary.ι_ι]
            rw [δ_zero_prismTetrahedronLarge_one P]
            rfl
          rw [hb]
          exact catInfinity.boundaryObj_eq _ (i := 0) (j := 1)
            (C := squareCornerCat (prismBottomSquare P) 1 0)
            (D := squareCornerCat (prismBottomSquare P) 1 1)
            (squareUpperBoundary_face_zero (prismBottomSquare P)))
    (coherentNerveTetrahedronSide B 0 1 ≫
        eqToHom (congrArg₂ (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hz)) ≫
      catInfinity.homInclusion (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismBottomSquare P) 1 1) =
    SSet.yonedaEquiv.symm (funSpacePrecomposeEdge (squareLeft (prismTopSquare P))
      (squareUpperCoherentEdge (prismBottomSquare P))).edge := by
  dsimp only
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 1
  let t := squareUpperFiller (prismBottomSquare P)
  let data := squareUpperTriangleData (prismBottomSquare P)
  let hx : tetraVertex B 0 = squareCornerCat (prismTopSquare P) 0 0 := by
    have h := tetraVertex_eq_of_boundaryObj_face
      (C := squareCornerCat (prismTopSquare P) 0 0) B 3 0 (by
        have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
            squareLowerBoundary (prismTopSquare P) := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
            (prismTetrahedronLarge P 1), boundary.ι_ι]
          rw [δ_three_prismTetrahedronLarge_one P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 2) (j := 0)
          (C := squareCornerCat (prismTopSquare P) 0 0)
          (D := squareCornerCat (prismTopSquare P) 0 1)
          (squareLowerBoundary_face_two (prismTopSquare P)))
    simpa using h
  let hy : tetraVertex B 1 = squareCornerCat (prismTopSquare P) 0 1 := by
    have h := tetraVertex_eq_of_boundaryObj_face
      (C := squareCornerCat (prismTopSquare P) 0 1) B 3 1 (by
        have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
            squareLowerBoundary (prismTopSquare P) := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
            (prismTetrahedronLarge P 1), boundary.ι_ι]
          rw [δ_three_prismTetrahedronLarge_one P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 2) (j := 1)
          (C := squareCornerCat (prismTopSquare P) 0 0)
          (D := squareCornerCat (prismTopSquare P) 0 1)
          (squareLowerBoundary_face_two (prismTopSquare P)))
    rw [show (3 : Fin 4).succAbove 1 = 1 by decide] at h
    exact h
  let hz : tetraVertex B 3 = squareCornerCat (prismBottomSquare P) 1 1 := by
    have h := tetraVertex_eq_of_boundaryObj_face
      (C := squareCornerCat (prismBottomSquare P) 1 1) B 0 2 (by
        have hb : (boundary 2).ι ≫ boundary.ι 0 ≫ B =
            squareUpperBoundary (prismBottomSquare P) := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 0) (boundary 3).ι
            (prismTetrahedronLarge P 1), boundary.ι_ι]
          rw [δ_zero_prismTetrahedronLarge_one P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 0) (j := 1)
          (C := squareCornerCat (prismBottomSquare P) 1 0)
          (D := squareCornerCat (prismBottomSquare P) 1 1)
          (squareUpperBoundary_face_zero (prismBottomSquare P)))
    simpa using h
  let ht : boundary.ι 0 ≫ B = t.val := by
    dsimp only [B, t]
    rw [← Category.assoc, boundary.ι_ι]
    exact δ_zero_prismTetrahedronLarge_one P
  let ce := (catInfinity.edgeEquiv.{u + 1}
    (squareCornerCat (prismTopSquare P) 0 0) (squareCornerCat (prismTopSquare P) 0 1)).symm
      (squareLeft (prismTopSquare P))
  let he : stdSimplex.δ (2 : Fin 3) ≫ boundary.ι 3 ≫ B =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv ce.val) := by
    have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
        squareLowerBoundary (prismTopSquare P) := by
      dsimp only [B]
      rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
        (prismTetrahedronLarge P 1), boundary.ι_ι]
      rw [δ_three_prismTetrahedronLarge_one P]
      rfl
    rw [← boundary.ι_ι (n := 1) (i := (2 : Fin 3))]
    simp only [Category.assoc]
    rw [hb, squareLowerBoundary_face_two]
    exact (Equiv.symm_apply_apply _ _).symm
  have hC : squareCornerCat (prismTopSquare P) 0 1 =
      squareCornerCat (prismBottomSquare P) 0 0 :=
    congrArg catInfinity.vertexEquiv (squareCornerVertex_prismTopSquare_one P 0)
  cases hC
  rw [coherentNerveTetrahedronSide_zero_one_eq]
  unfold squareUpperCoherentEdge
  exact tetraSidePrecomposePath_to_funSpacePrecomposeEdge
    B (squareUpperBoundary (prismBottomSquare P)) t ht hx hy hz data
    (squareUpperBoundary_face_two (prismBottomSquare P))
    (squareUpperBoundary_face_zero (prismBottomSquare P))
    (squareUpperBoundary_face_one (prismBottomSquare P)) (squareLeft (prismTopSquare P)) he

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The postcomposition side of the second prism tetrahedron maps to the postcomposition of the
top square's lower coherent edge. -/
theorem prismTetrahedron_one_side_one_one :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 1
    let hx : tetraVertex B 0 = squareCornerCat (prismTopSquare P) 0 0 :=
      tetraVertex_eq_of_boundaryObj_face
        (C := squareCornerCat (prismTopSquare P) 0 0) B 3 0 (by
          have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
              squareLowerBoundary (prismTopSquare P) := by
            dsimp only [B]
            rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
              (prismTetrahedronLarge P 1), boundary.ι_ι]
            rw [δ_three_prismTetrahedronLarge_one P]
            rfl
          rw [hb]
          exact catInfinity.boundaryObj_eq _ (i := 2) (j := 0)
            (C := squareCornerCat (prismTopSquare P) 0 0)
            (D := squareCornerCat (prismTopSquare P) 0 1)
            (squareLowerBoundary_face_two (prismTopSquare P)))
    let _hy : tetraVertex B 2 = squareCornerCat (prismTopSquare P) 1 1 :=
      tetraVertex_eq_of_boundaryObj_face
        (C := squareCornerCat (prismTopSquare P) 1 1) B 3 2 (by
          have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
              squareLowerBoundary (prismTopSquare P) := by
            dsimp only [B]
            rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
              (prismTetrahedronLarge P 1), boundary.ι_ι]
            rw [δ_three_prismTetrahedronLarge_one P]
            rfl
          rw [hb]
          exact catInfinity.boundaryObj_eq _ (i := 0) (j := 1)
            (C := squareCornerCat (prismTopSquare P) 0 1)
            (D := squareCornerCat (prismTopSquare P) 1 1)
            (squareLowerBoundary_face_zero (prismTopSquare P)))
    let hz : tetraVertex B 3 = squareCornerCat (prismBottomSquare P) 1 1 :=
      tetraVertex_eq_of_boundaryObj_face
        (C := squareCornerCat (prismBottomSquare P) 1 1) B 0 2 (by
          have hb : (boundary 2).ι ≫ boundary.ι 0 ≫ B =
              squareUpperBoundary (prismBottomSquare P) := by
            dsimp only [B]
            rw [← Category.assoc (boundary.ι 0) (boundary 3).ι
              (prismTetrahedronLarge P 1), boundary.ι_ι]
            rw [δ_zero_prismTetrahedronLarge_one P]
            rfl
          rw [hb]
          exact catInfinity.boundaryObj_eq _ (i := 0) (j := 1)
            (C := squareCornerCat (prismBottomSquare P) 1 0)
            (D := squareCornerCat (prismBottomSquare P) 1 1)
            (squareUpperBoundary_face_zero (prismBottomSquare P)))
    (coherentNerveTetrahedronSide B 1 1 ≫
        eqToHom (congrArg₂ (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hz)) ≫
      catInfinity.homInclusion (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismBottomSquare P) 1 1) =
    SSet.yonedaEquiv.symm (funSpacePostcomposeEdge (squareRight (prismBottomSquare P))
      (squareLowerCoherentEdge (prismTopSquare P))).edge := by
  dsimp only
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 1
  let t := squareLowerFiller (prismTopSquare P)
  let data := squareLowerTriangleData (prismTopSquare P)
  let hx : tetraVertex B 0 = squareCornerCat (prismTopSquare P) 0 0 := by
    have h := tetraVertex_eq_of_boundaryObj_face
      (C := squareCornerCat (prismTopSquare P) 0 0) B 3 0 (by
        have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
            squareLowerBoundary (prismTopSquare P) := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
            (prismTetrahedronLarge P 1), boundary.ι_ι]
          rw [δ_three_prismTetrahedronLarge_one P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 2) (j := 0)
          (C := squareCornerCat (prismTopSquare P) 0 0)
          (D := squareCornerCat (prismTopSquare P) 0 1)
          (squareLowerBoundary_face_two (prismTopSquare P)))
    simpa using h
  let hy : tetraVertex B 2 = squareCornerCat (prismTopSquare P) 1 1 := by
    have h := tetraVertex_eq_of_boundaryObj_face
      (C := squareCornerCat (prismTopSquare P) 1 1) B 3 2 (by
        have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
            squareLowerBoundary (prismTopSquare P) := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
            (prismTetrahedronLarge P 1), boundary.ι_ι]
          rw [δ_three_prismTetrahedronLarge_one P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 0) (j := 1)
          (C := squareCornerCat (prismTopSquare P) 0 1)
          (D := squareCornerCat (prismTopSquare P) 1 1)
          (squareLowerBoundary_face_zero (prismTopSquare P)))
    rw [show (3 : Fin 4).succAbove 2 = 2 by decide] at h
    exact h
  let hz : tetraVertex B 3 = squareCornerCat (prismBottomSquare P) 1 1 := by
    have h := tetraVertex_eq_of_boundaryObj_face
      (C := squareCornerCat (prismBottomSquare P) 1 1) B 0 2 (by
        have hb : (boundary 2).ι ≫ boundary.ι 0 ≫ B =
            squareUpperBoundary (prismBottomSquare P) := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 0) (boundary 3).ι
            (prismTetrahedronLarge P 1), boundary.ι_ι]
          rw [δ_zero_prismTetrahedronLarge_one P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 0) (j := 1)
          (C := squareCornerCat (prismBottomSquare P) 1 0)
          (D := squareCornerCat (prismBottomSquare P) 1 1)
          (squareUpperBoundary_face_zero (prismBottomSquare P)))
    simpa using h
  let ht : boundary.ι 3 ≫ B = t.val := by
    dsimp only [B, t]
    rw [← Category.assoc, boundary.ι_ι]
    exact δ_three_prismTetrahedronLarge_one P
  let ce := (catInfinity.edgeEquiv.{u + 1}
    (squareCornerCat (prismBottomSquare P) 1 0) (squareCornerCat (prismBottomSquare P) 1 1)).symm
      (squareRight (prismBottomSquare P))
  let he : stdSimplex.δ (0 : Fin 3) ≫ boundary.ι 0 ≫ B =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv ce.val) := by
    have hb : (boundary 2).ι ≫ boundary.ι 0 ≫ B =
        squareUpperBoundary (prismBottomSquare P) := by
      dsimp only [B]
      rw [← Category.assoc (boundary.ι 0) (boundary 3).ι
        (prismTetrahedronLarge P 1), boundary.ι_ι]
      rw [δ_zero_prismTetrahedronLarge_one P]
      rfl
    rw [← boundary.ι_ι (n := 1) (i := (0 : Fin 3))]
    simp only [Category.assoc]
    rw [hb, squareUpperBoundary_face_zero]
    exact (Equiv.symm_apply_apply _ _).symm
  have hC : squareCornerCat (prismTopSquare P) 1 1 =
      squareCornerCat (prismBottomSquare P) 1 0 :=
    congrArg catInfinity.vertexEquiv (squareCornerVertex_prismTopSquare_one P 1)
  cases hC
  rw [coherentNerveTetrahedronSide_one_one_eq]
  unfold squareLowerCoherentEdge
  exact tetraSidePostcomposePath_to_funSpacePostcomposeEdge
    B (squareLowerBoundary (prismTopSquare P)) t ht hx hy hz data
    (squareLowerBoundary_face_two (prismTopSquare P))
    (squareLowerBoundary_face_zero (prismTopSquare P))
    (squareLowerBoundary_face_one (prismTopSquare P)) (squareRight (prismBottomSquare P)) he

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The precomposition side of the last prism tetrahedron maps to the precomposition of the
bottom square's lower coherent edge. -/
theorem prismTetrahedron_two_side_zero_one :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 2
    let hx : tetraVertex B 0 = squareCornerCat (prismTopSquare P) 0 0 :=
      tetraVertex_eq_of_boundaryObj_face
        (C := squareCornerCat (prismTopSquare P) 0 0) B 3 0 (by
          have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
              prismLeftSideBoundary P := by
            dsimp only [B]
            rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
              (prismTetrahedronLarge P 2), boundary.ι_ι]
            rw [δ_three_prismTetrahedronLarge_two P]
            rfl
          rw [hb]
          exact catInfinity.boundaryObj_eq _ (i := 2) (j := 0)
            (C := squareCornerCat (prismTopSquare P) 0 0)
            (D := squareCornerCat (prismTopSquare P) 0 1)
            (prismLeftSideBoundary_face_two P))
    let _hy : tetraVertex B 1 = squareCornerCat (prismTopSquare P) 0 1 :=
      tetraVertex_eq_of_boundaryObj_face
        (C := squareCornerCat (prismTopSquare P) 0 1) B 3 1 (by
          have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
              prismLeftSideBoundary P := by
            dsimp only [B]
            rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
              (prismTetrahedronLarge P 2), boundary.ι_ι]
            rw [δ_three_prismTetrahedronLarge_two P]
            rfl
          rw [hb]
          exact catInfinity.boundaryObj_eq _ (i := 2) (j := 1)
            (C := squareCornerCat (prismTopSquare P) 0 0)
            (D := squareCornerCat (prismTopSquare P) 0 1)
            (prismLeftSideBoundary_face_two P))
    let hz : tetraVertex B 3 = squareCornerCat (prismBottomSquare P) 1 1 :=
      tetraVertex_eq_of_boundaryObj_face
        (C := squareCornerCat (prismBottomSquare P) 1 1) B 0 2 (by
          have hb : (boundary 2).ι ≫ boundary.ι 0 ≫ B =
              squareLowerBoundary (prismBottomSquare P) := by
            dsimp only [B]
            rw [← Category.assoc (boundary.ι 0) (boundary 3).ι
              (prismTetrahedronLarge P 2), boundary.ι_ι]
            rw [δ_zero_prismTetrahedronLarge_two P]
            rfl
          rw [hb]
          exact catInfinity.boundaryObj_eq _ (i := 0) (j := 1)
            (C := squareCornerCat (prismBottomSquare P) 0 1)
            (D := squareCornerCat (prismBottomSquare P) 1 1)
            (squareLowerBoundary_face_zero (prismBottomSquare P)))
    (coherentNerveTetrahedronSide B 0 1 ≫
        eqToHom (congrArg₂ (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hz)) ≫
      catInfinity.homInclusion (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismBottomSquare P) 1 1) =
    SSet.yonedaEquiv.symm (funSpacePrecomposeEdge (squareLeft (prismTopSquare P))
      (squareLowerCoherentEdge (prismBottomSquare P))).edge := by
  dsimp only
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 2
  let t := squareLowerFiller (prismBottomSquare P)
  let data := squareLowerTriangleData (prismBottomSquare P)
  let hx : tetraVertex B 0 = squareCornerCat (prismTopSquare P) 0 0 := by
    have h := tetraVertex_eq_of_boundaryObj_face
      (C := squareCornerCat (prismTopSquare P) 0 0) B 3 0 (by
        have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
            prismLeftSideBoundary P := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
            (prismTetrahedronLarge P 2), boundary.ι_ι]
          rw [δ_three_prismTetrahedronLarge_two P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 2) (j := 0)
          (C := squareCornerCat (prismTopSquare P) 0 0)
          (D := squareCornerCat (prismTopSquare P) 0 1)
          (prismLeftSideBoundary_face_two P))
    simpa using h
  let hy : tetraVertex B 1 = squareCornerCat (prismTopSquare P) 0 1 := by
    have h := tetraVertex_eq_of_boundaryObj_face
      (C := squareCornerCat (prismTopSquare P) 0 1) B 3 1 (by
        have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
            prismLeftSideBoundary P := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
            (prismTetrahedronLarge P 2), boundary.ι_ι]
          rw [δ_three_prismTetrahedronLarge_two P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 2) (j := 1)
          (C := squareCornerCat (prismTopSquare P) 0 0)
          (D := squareCornerCat (prismTopSquare P) 0 1)
          (prismLeftSideBoundary_face_two P))
    rw [show (3 : Fin 4).succAbove 1 = 1 by decide] at h
    exact h
  let hz : tetraVertex B 3 = squareCornerCat (prismBottomSquare P) 1 1 := by
    have h := tetraVertex_eq_of_boundaryObj_face
      (C := squareCornerCat (prismBottomSquare P) 1 1) B 0 2 (by
        have hb : (boundary 2).ι ≫ boundary.ι 0 ≫ B =
            squareLowerBoundary (prismBottomSquare P) := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 0) (boundary 3).ι
            (prismTetrahedronLarge P 2), boundary.ι_ι]
          rw [δ_zero_prismTetrahedronLarge_two P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 0) (j := 1)
          (C := squareCornerCat (prismBottomSquare P) 0 1)
          (D := squareCornerCat (prismBottomSquare P) 1 1)
          (squareLowerBoundary_face_zero (prismBottomSquare P)))
    simpa using h
  let ht : boundary.ι 0 ≫ B = t.val := by
    dsimp only [B, t]
    rw [← Category.assoc, boundary.ι_ι]
    exact δ_zero_prismTetrahedronLarge_two P
  let ce := (catInfinity.edgeEquiv.{u + 1}
    (squareCornerCat (prismTopSquare P) 0 0) (squareCornerCat (prismTopSquare P) 0 1)).symm
      (squareLeft (prismTopSquare P))
  let he : stdSimplex.δ (2 : Fin 3) ≫ boundary.ι 3 ≫ B =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv ce.val) := by
    have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B =
        prismLeftSideBoundary P := by
      dsimp only [B]
      rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
        (prismTetrahedronLarge P 2), boundary.ι_ι]
      rw [δ_three_prismTetrahedronLarge_two P]
      rfl
    rw [← boundary.ι_ι (n := 1) (i := (2 : Fin 3))]
    simp only [Category.assoc]
    rw [hb, prismLeftSideBoundary_face_two P]
    exact (Equiv.symm_apply_apply _ _).symm
  have hC : squareCornerCat (prismTopSquare P) 0 1 =
      squareCornerCat (prismBottomSquare P) 0 0 :=
    congrArg catInfinity.vertexEquiv (squareCornerVertex_prismTopSquare_one P 0)
  cases hC
  rw [coherentNerveTetrahedronSide_zero_one_eq]
  unfold squareLowerCoherentEdge
  exact tetraSidePrecomposePath_to_funSpacePrecomposeEdge
    B (squareLowerBoundary (prismBottomSquare P)) t ht hx hy hz data
    (squareLowerBoundary_face_two (prismBottomSquare P))
    (squareLowerBoundary_face_zero (prismBottomSquare P))
    (squareLowerBoundary_face_one (prismBottomSquare P)) (squareLeft (prismTopSquare P)) he

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The postcomposition side of the last prism tetrahedron maps to the postcomposition of the
left triangular side's coherent edge. -/
theorem prismTetrahedron_two_side_one_one :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 2
    let hx : tetraVertex B 0 = squareCornerCat (prismTopSquare P) 0 0 :=
      tetraVertex_eq_of_boundaryObj_face
        (C := squareCornerCat (prismTopSquare P) 0 0) B 3 0 (by
          have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B = prismLeftSideBoundary P := by
            dsimp only [B]
            rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
              (prismTetrahedronLarge P 2), boundary.ι_ι]
            rw [δ_three_prismTetrahedronLarge_two P]
            rfl
          rw [hb]
          exact catInfinity.boundaryObj_eq _ (i := 2) (j := 0)
            (C := squareCornerCat (prismTopSquare P) 0 0)
            (D := squareCornerCat (prismTopSquare P) 0 1)
            (prismLeftSideBoundary_face_two P))
    let _hy : tetraVertex B 2 = squareCornerCat (prismOuterSquare P) 0 1 :=
      tetraVertex_eq_of_boundaryObj_face
        (C := squareCornerCat (prismOuterSquare P) 0 1) B 3 2 (by
          have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B = prismLeftSideBoundary P := by
            dsimp only [B]
            rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
              (prismTetrahedronLarge P 2), boundary.ι_ι]
            rw [δ_three_prismTetrahedronLarge_two P]
            rfl
          rw [hb]
          exact catInfinity.boundaryObj_eq _ (i := 0) (j := 1)
            (C := squareCornerCat (prismTopSquare P) 0 1)
            (D := squareCornerCat (prismOuterSquare P) 0 1)
            (prismLeftSideBoundary_face_zero P))
    let hz : tetraVertex B 3 = squareCornerCat (prismBottomSquare P) 1 1 :=
      tetraVertex_eq_of_boundaryObj_face
        (C := squareCornerCat (prismBottomSquare P) 1 1) B 0 2 (by
          have hb : (boundary 2).ι ≫ boundary.ι 0 ≫ B =
              squareLowerBoundary (prismBottomSquare P) := by
            dsimp only [B]
            rw [← Category.assoc (boundary.ι 0) (boundary 3).ι
              (prismTetrahedronLarge P 2), boundary.ι_ι]
            rw [δ_zero_prismTetrahedronLarge_two P]
            rfl
          rw [hb]
          exact catInfinity.boundaryObj_eq _ (i := 0) (j := 1)
            (C := squareCornerCat (prismBottomSquare P) 0 1)
            (D := squareCornerCat (prismBottomSquare P) 1 1)
            (squareLowerBoundary_face_zero (prismBottomSquare P)))
    (coherentNerveTetrahedronSide B 1 1 ≫
        eqToHom (congrArg₂ (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hz)) ≫
      catInfinity.homInclusion (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismBottomSquare P) 1 1) =
    SSet.yonedaEquiv.symm (funSpacePostcomposeEdge (squareBottom (prismBottomSquare P))
      (prismLeftSideCoherentEdge P)).edge := by
  dsimp only
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 2
  let t := prismLeftSideFiller P
  let data := prismLeftSideData P
  let hx : tetraVertex B 0 = squareCornerCat (prismTopSquare P) 0 0 := by
    have h := tetraVertex_eq_of_boundaryObj_face
      (C := squareCornerCat (prismTopSquare P) 0 0) B 3 0 (by
        have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B = prismLeftSideBoundary P := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
            (prismTetrahedronLarge P 2), boundary.ι_ι]
          rw [δ_three_prismTetrahedronLarge_two P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 2) (j := 0)
          (C := squareCornerCat (prismTopSquare P) 0 0)
          (D := squareCornerCat (prismTopSquare P) 0 1)
          (prismLeftSideBoundary_face_two P))
    simpa using h
  let hy : tetraVertex B 2 = squareCornerCat (prismOuterSquare P) 0 1 := by
    have h := tetraVertex_eq_of_boundaryObj_face
      (C := squareCornerCat (prismOuterSquare P) 0 1) B 3 2 (by
        have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B = prismLeftSideBoundary P := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
            (prismTetrahedronLarge P 2), boundary.ι_ι]
          rw [δ_three_prismTetrahedronLarge_two P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 0) (j := 1)
          (C := squareCornerCat (prismTopSquare P) 0 1)
          (D := squareCornerCat (prismOuterSquare P) 0 1)
          (prismLeftSideBoundary_face_zero P))
    rw [show (3 : Fin 4).succAbove 2 = 2 by decide] at h
    exact h
  let hz : tetraVertex B 3 = squareCornerCat (prismBottomSquare P) 1 1 := by
    have h := tetraVertex_eq_of_boundaryObj_face
      (C := squareCornerCat (prismBottomSquare P) 1 1) B 0 2 (by
        have hb : (boundary 2).ι ≫ boundary.ι 0 ≫ B =
            squareLowerBoundary (prismBottomSquare P) := by
          dsimp only [B]
          rw [← Category.assoc (boundary.ι 0) (boundary 3).ι
            (prismTetrahedronLarge P 2), boundary.ι_ι]
          rw [δ_zero_prismTetrahedronLarge_two P]
          rfl
        rw [hb]
        exact catInfinity.boundaryObj_eq _ (i := 0) (j := 1)
          (C := squareCornerCat (prismBottomSquare P) 0 1)
          (D := squareCornerCat (prismBottomSquare P) 1 1)
          (squareLowerBoundary_face_zero (prismBottomSquare P)))
    simpa using h
  let ht : boundary.ι 3 ≫ B = t.val := by
    dsimp only [B, t]
    rw [← Category.assoc, boundary.ι_ι]
    exact δ_three_prismTetrahedronLarge_two P
  let ce := (catInfinity.edgeEquiv.{u + 1}
    (squareCornerCat (prismBottomSquare P) 0 1) (squareCornerCat (prismBottomSquare P) 1 1)).symm
      (squareBottom (prismBottomSquare P))
  let he : stdSimplex.δ (0 : Fin 3) ≫ boundary.ι 0 ≫ B =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv ce.val) := by
    have hb : (boundary 2).ι ≫ boundary.ι 0 ≫ B =
        squareLowerBoundary (prismBottomSquare P) := by
      dsimp only [B]
      rw [← Category.assoc (boundary.ι 0) (boundary 3).ι
        (prismTetrahedronLarge P 2), boundary.ι_ι]
      rw [δ_zero_prismTetrahedronLarge_two P]
      rfl
    rw [← boundary.ι_ι (n := 1) (i := (0 : Fin 3))]
    simp only [Category.assoc]
    rw [hb, squareLowerBoundary_face_zero]
    exact (Equiv.symm_apply_apply _ _).symm
  have hC : squareCornerCat (prismOuterSquare P) 0 1 =
      squareCornerCat (prismBottomSquare P) 0 1 :=
    congrArg catInfinity.vertexEquiv (squareCornerVertex_prismBottomSquare_one P 0).symm
  cases hC
  rw [coherentNerveTetrahedronSide_one_one_eq]
  unfold prismLeftSideCoherentEdge
  exact tetraSidePostcomposePath_to_funSpacePostcomposeEdge
    B (prismLeftSideBoundary P) t ht hx hy hz data
    (prismLeftSideBoundary_face_two P) (prismLeftSideBoundary_face_zero P)
    (prismLeftSideBoundary_face_one P) (squareBottom (prismBottomSquare P)) he

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first canonical comparison of the first prism tetrahedron, transported to the outer
square's endpoints, is the outer upper comparison. -/
theorem prismTetrahedron_zero_canonicalComparison_one_zero :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 0
    let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 0)
    ∀ (hx : tetraCat B 0 = squareCornerCat (prismOuterSquare P) 0 0)
      (hz : tetraCat B 3 = squareCornerCat (prismOuterSquare P) 1 1)
      (hf₀ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz (tetraSquareFunctor₀ B) =
        squareDiagonal (prismOuterSquare P))
      (hf₁ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz (tetraSquareFunctor₁ B) =
        squareTop (prismOuterSquare P) ≫ squareRight (prismOuterSquare P)),
    TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIsoOfEq hf₀ hf₁
      (TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIso hx hz
        S.canonicalComparison₀₁) = squareUpperComparison (prismOuterSquare P) := by
  dsimp only
  intro hx hz hf₀ hf₁
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 0
  let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 0)
  have htransfer := prismTetrahedron_zero_side_one_zero P
  change (coherentNerveTetrahedronSide B 1 0 ≫
      eqToHom (congrArg₂
        (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hz)) ≫
      catInfinity.homInclusion (squareCornerCat (prismOuterSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 1 1) = _ at htransfer
  exact S.canonicalComparison₀₁_transport_eq_of_side₁₀ hx hz
    (squareUpperCoherentEdge (prismOuterSquare P))
    (squareUpperCoherentEdge_isIso (prismOuterSquare P)) hf₀ hf₁ htransfer
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The third canonical comparison of the last prism tetrahedron, transported to the outer
square's endpoints, is the outer lower comparison. -/
theorem prismTetrahedron_two_canonicalComparison_zero_zero :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 2
    let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 2)
    ∀ (hx : tetraCat B 0 = squareCornerCat (prismOuterSquare P) 0 0)
      (hz : tetraCat B 3 = squareCornerCat (prismOuterSquare P) 1 1)
      (hf₀ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz (tetraSquareFunctor₀ B) =
        squareDiagonal (prismOuterSquare P))
      (hf₂ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz (tetraSquareFunctor₂ B) =
        squareLeft (prismOuterSquare P) ≫ squareBottom (prismOuterSquare P)),
    TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIsoOfEq hf₀ hf₂
      (TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIso hx hz
        S.canonicalComparison₀₂) = squareLowerComparison (prismOuterSquare P) := by
  dsimp only
  intro hx hz hf₀ hf₂
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 2
  let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 2)
  have htransfer := prismTetrahedron_two_side_zero_zero P
  change (coherentNerveTetrahedronSide B 0 0 ≫
      eqToHom (congrArg₂
        (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hz)) ≫
      catInfinity.homInclusion (squareCornerCat (prismOuterSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 1 1) = _ at htransfer
  exact S.canonicalComparison₀₂_transport_eq_of_side₀₀ hx hz
    (squareLowerCoherentEdge (prismOuterSquare P))
    (squareLowerCoherentEdge_isIso (prismOuterSquare P)) hf₀ hf₂ htransfer
/-- The first internal triangular face of a prism, in prism coordinates. -/
@[expose] def prismInternalZeroSimplex :
    (Δ[2] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] :=
  stdSimplex.δ (1 : Fin 4) ≫ prismTetrahedronSimplex.{u} 0

/-- The first internal triangular face of a prism in `largeCatInfinity`. -/
@[expose] def prismInternalZeroLarge :
    (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
  prismInternalZeroSimplex ≫ P ≫ rTop.ι

set_option backward.isDefEq.respectTransparency false in
theorem δ_two_prismInternalZeroSimplex :
    stdSimplex.δ (2 : Fin 3) ≫ prismInternalZeroSimplex.{u} =
      squareDiag.{u} ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem δ_zero_prismInternalZeroSimplex :
    stdSimplex.δ (0 : Fin 3) ≫ prismInternalZeroSimplex.{u} =
      leftCylinderEndpoint 1 Δ[1] ≫
        ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem δ_one_prismInternalZeroSimplex :
    stdSimplex.δ (1 : Fin 3) ≫ prismInternalZeroSimplex.{u} =
      squareDiag.{u} ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
/-- The boundary of the first internal triangular face of a prism. -/
@[expose] def prismInternalZeroBoundary :
    (∂Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
  (boundary 2).ι ≫ prismInternalZeroLarge P

/-- The first internal triangular face of a prism, as a filler of its boundary. -/
@[expose] def prismInternalZeroFiller : NerveFillers (prismInternalZeroBoundary P) :=
  ⟨prismInternalZeroLarge P, by simp [prismInternalZeroBoundary]⟩

theorem prismInternalZeroBoundary_face_two :
    boundary.ι 2 ≫ prismInternalZeroBoundary P =
      ((catInfinity.edgeEquiv.{u + 1} (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismTopSquare P) 1 1)).symm
          (squareDiagonal (prismTopSquare P))).val := by
  change boundary.ι 2 ≫ ((boundary 2).ι ≫ prismInternalZeroLarge P) = _
  rw [← Category.assoc, boundary.ι_ι]
  change stdSimplex.δ (2 : Fin 3) ≫ (prismInternalZeroSimplex.{u} ≫ P ≫ rTop.ι) = _
  rw [← Category.assoc, δ_two_prismInternalZeroSimplex]
  exact coherentEdge_eq_symm (squareDiagEdge (prismTopSquare P) ≫ rTop.ι)
    (squareDiagEdge_src (prismTopSquare P)) (squareDiagEdge_tgt (prismTopSquare P))

theorem prismInternalZeroBoundary_face_zero :
    boundary.ι 0 ≫ prismInternalZeroBoundary P =
      ((catInfinity.edgeEquiv.{u + 1} (squareCornerCat (prismTopSquare P) 1 1)
        (squareCornerCat (prismOuterSquare P) 1 1)).symm
          (prismRightBottomFunctor P)).val := by
  change boundary.ι 0 ≫ ((boundary 2).ι ≫ prismInternalZeroLarge P) = _
  rw [← Category.assoc, boundary.ι_ι]
  change stdSimplex.δ (0 : Fin 3) ≫ (prismInternalZeroSimplex.{u} ≫ P ≫ rTop.ι) = _
  rw [← Category.assoc, δ_zero_prismInternalZeroSimplex]
  change squareRightEdge (prismBottomSquare P) ≫ rTop.ι = _
  have hsrc := (squareRightEdge_src (prismBottomSquare P)).trans
    (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismTopSquare_one P 1))
  have htgt := (squareRightEdge_tgt (prismBottomSquare P)).trans
    (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismBottomSquare_one P 1))
  have h := coherentEdge_eq_symm (squareRightEdge (prismBottomSquare P) ≫ rTop.ι) hsrc htgt
  rw [h]
  congr 1

theorem prismInternalZeroBoundary_face_one :
    boundary.ι 1 ≫ prismInternalZeroBoundary P =
      ((catInfinity.edgeEquiv.{u + 1} (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 1 1)).symm
          (squareDiagonal (prismOuterSquare P))).val := by
  change boundary.ι 1 ≫ ((boundary 2).ι ≫ prismInternalZeroLarge P) = _
  rw [← Category.assoc, boundary.ι_ι]
  change stdSimplex.δ (1 : Fin 3) ≫ (prismInternalZeroSimplex.{u} ≫ P ≫ rTop.ι) = _
  rw [← Category.assoc, δ_one_prismInternalZeroSimplex]
  exact coherentEdge_eq_symm (squareDiagEdge (prismOuterSquare P) ≫ rTop.ι)
    (squareDiagEdge_src (prismOuterSquare P)) (squareDiagEdge_tgt (prismOuterSquare P))

/-- Endpoint data for the first internal triangular face of a prism. -/
theorem prismInternalZeroData :
    CoherentTriangleFunctorEdgeData
      (C₀ := squareCornerCat (prismTopSquare P) 0 0)
      (C₁ := squareCornerCat (prismTopSquare P) 1 1)
      (C₂ := squareCornerCat (prismOuterSquare P) 1 1)
      (f := squareDiagonal (prismTopSquare P)) (g := prismRightBottomFunctor P)
      (h := squareDiagonal (prismOuterSquare P)) (prismInternalZeroBoundary P) := by
  apply coherentTriangleFunctorEdgeData
  · exact prismInternalZeroBoundary_face_two P
  · exact prismInternalZeroBoundary_face_zero P
  · exact prismInternalZeroBoundary_face_one P
  · exact prismInternalZeroFiller P
  · simpa using catInfinity.boundaryObj_eq _ (i := 2) (j := 0)
      (prismInternalZeroBoundary_face_two P)
  · have hidx : Fin.succAbove (2 : Fin 3) (1 : Fin 2) = 1 := by decide
    have h := catInfinity.boundaryObj_eq _ (i := 2) (j := 1)
      (prismInternalZeroBoundary_face_two P)
    rw [hidx] at h
    simpa using h
  · simpa using catInfinity.boundaryObj_eq _ (i := 0) (j := 1)
      (prismInternalZeroBoundary_face_zero P)

/-- The coherent functor-space edge of the first internal triangular face of a prism. -/
@[expose] def prismInternalZeroCoherentEdge :
    Edge (funSpaceVertex (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 1 1) (squareDiagonal (prismOuterSquare P)))
      (funSpaceVertex (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 1 1)
          (squareDiagonal (prismTopSquare P) ≫ prismRightBottomFunctor P)) :=
  coherentNerveTriangleFunctorEdge (prismInternalZeroBoundary P)
    (prismInternalZeroBoundary_face_two P) (prismInternalZeroBoundary_face_zero P)
    (prismInternalZeroBoundary_face_one P) (prismInternalZeroFiller P)
    (prismInternalZeroData P).hEnd (prismInternalZeroData P).hsrc (prismInternalZeroData P).htgt

/-- The first internal coherent edge is invertible in the homotopy category. -/
theorem prismInternalZeroCoherentEdge_isIso :
    IsIso (homMk (prismInternalZeroCoherentEdge P)) :=
  isIso_homMk_coherentNerveTriangleFunctorEdge (prismInternalZeroBoundary P)
    (prismInternalZeroBoundary_face_two P) (prismInternalZeroBoundary_face_zero P)
    (prismInternalZeroBoundary_face_one P) (prismInternalZeroFiller P)
    (prismInternalZeroData P).hEnd (prismInternalZeroData P).hsrc (prismInternalZeroData P).htgt

/-- The comparison isomorphism of the first internal triangular face of a prism. -/
@[expose] def prismInternalZeroComparison :
    mapHomotopyCategory (squareDiagonal (prismOuterSquare P)) ≅
      mapHomotopyCategory (squareDiagonal (prismTopSquare P) ≫ prismRightBottomFunctor P) :=
  natIsoOfFunSpaceEdge (prismInternalZeroCoherentEdge P) (prismInternalZeroCoherentEdge_isIso P)
/-- The second internal triangular face of a prism, in prism coordinates. -/
@[expose] def prismInternalOneSimplex :
    (Δ[2] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] :=
  stdSimplex.δ (2 : Fin 4) ≫ prismTetrahedronSimplex.{u} 1

/-- The second internal triangular face of a prism in `largeCatInfinity`. -/
@[expose] def prismInternalOneLarge :
    (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
  prismInternalOneSimplex ≫ P ≫ rTop.ι

set_option backward.isDefEq.respectTransparency false in
theorem δ_two_prismInternalOneSimplex :
    stdSimplex.δ (2 : Fin 3) ≫ prismInternalOneSimplex.{u} =
      leftCylinderEndpoint 0 Δ[1] ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem δ_zero_prismInternalOneSimplex :
    stdSimplex.δ (0 : Fin 3) ≫ prismInternalOneSimplex.{u} =
      squareDiag.{u} ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem δ_one_prismInternalOneSimplex :
    stdSimplex.δ (1 : Fin 3) ≫ prismInternalOneSimplex.{u} =
      squareDiag.{u} ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro a
    fin_cases a <;> rfl

/-- The boundary of the second internal triangular face of a prism. -/
@[expose] def prismInternalOneBoundary :
    (∂Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
  (boundary 2).ι ≫ prismInternalOneLarge P

/-- The second internal triangular face of a prism, as a filler of its boundary. -/
@[expose] def prismInternalOneFiller : NerveFillers (prismInternalOneBoundary P) :=
  ⟨prismInternalOneLarge P, by simp [prismInternalOneBoundary]⟩

theorem prismInternalOneBoundary_face_two :
    boundary.ι 2 ≫ prismInternalOneBoundary P =
      ((catInfinity.edgeEquiv.{u + 1} (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismTopSquare P) 0 1)).symm
          (squareLeft (prismTopSquare P))).val := by
  change boundary.ι 2 ≫ ((boundary 2).ι ≫ prismInternalOneLarge P) = _
  rw [← Category.assoc, boundary.ι_ι]
  change stdSimplex.δ (2 : Fin 3) ≫ (prismInternalOneSimplex.{u} ≫ P ≫ rTop.ι) = _
  rw [← Category.assoc, δ_two_prismInternalOneSimplex]
  exact coherentEdge_eq_symm (squareLeftEdge (prismTopSquare P) ≫ rTop.ι)
    (squareLeftEdge_src (prismTopSquare P)) (squareLeftEdge_tgt (prismTopSquare P))

theorem prismInternalOneBoundary_face_zero :
    boundary.ι 0 ≫ prismInternalOneBoundary P =
      ((catInfinity.edgeEquiv.{u + 1} (squareCornerCat (prismTopSquare P) 0 1)
        (squareCornerCat (prismOuterSquare P) 1 1)).symm
          (squareDiagonal (prismBottomSquare P))).val := by
  change boundary.ι 0 ≫ ((boundary 2).ι ≫ prismInternalOneLarge P) = _
  rw [← Category.assoc, boundary.ι_ι]
  change stdSimplex.δ (0 : Fin 3) ≫ (prismInternalOneSimplex.{u} ≫ P ≫ rTop.ι) = _
  rw [← Category.assoc, δ_zero_prismInternalOneSimplex]
  change squareDiagEdge (prismBottomSquare P) ≫ rTop.ι = _
  have hsrc := (squareDiagEdge_src (prismBottomSquare P)).trans
    (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismTopSquare_one P 0))
  have htgt := (squareDiagEdge_tgt (prismBottomSquare P)).trans
    (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismBottomSquare_one P 1))
  have h := coherentEdge_eq_symm (squareDiagEdge (prismBottomSquare P) ≫ rTop.ι) hsrc htgt
  rw [h]
  congr 1

theorem prismInternalOneBoundary_face_one :
    boundary.ι 1 ≫ prismInternalOneBoundary P =
      ((catInfinity.edgeEquiv.{u + 1} (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 1 1)).symm
          (squareDiagonal (prismOuterSquare P))).val := by
  change boundary.ι 1 ≫ ((boundary 2).ι ≫ prismInternalOneLarge P) = _
  rw [← Category.assoc, boundary.ι_ι]
  change stdSimplex.δ (1 : Fin 3) ≫ (prismInternalOneSimplex.{u} ≫ P ≫ rTop.ι) = _
  rw [← Category.assoc, δ_one_prismInternalOneSimplex]
  exact coherentEdge_eq_symm (squareDiagEdge (prismOuterSquare P) ≫ rTop.ι)
    (squareDiagEdge_src (prismOuterSquare P)) (squareDiagEdge_tgt (prismOuterSquare P))

/-- Endpoint data for the second internal triangular face of a prism. -/
theorem prismInternalOneData :
    CoherentTriangleFunctorEdgeData
      (C₀ := squareCornerCat (prismTopSquare P) 0 0)
      (C₁ := squareCornerCat (prismTopSquare P) 0 1)
      (C₂ := squareCornerCat (prismOuterSquare P) 1 1)
      (f := squareLeft (prismTopSquare P)) (g := squareDiagonal (prismBottomSquare P))
      (h := squareDiagonal (prismOuterSquare P)) (prismInternalOneBoundary P) := by
  apply coherentTriangleFunctorEdgeData
  · exact prismInternalOneBoundary_face_two P
  · exact prismInternalOneBoundary_face_zero P
  · exact prismInternalOneBoundary_face_one P
  · exact prismInternalOneFiller P
  · simpa using catInfinity.boundaryObj_eq _ (i := 2) (j := 0)
      (prismInternalOneBoundary_face_two P)
  · have hidx : Fin.succAbove (2 : Fin 3) (1 : Fin 2) = 1 := by decide
    have h := catInfinity.boundaryObj_eq _ (i := 2) (j := 1)
      (prismInternalOneBoundary_face_two P)
    rw [hidx] at h
    simpa using h
  · simpa using catInfinity.boundaryObj_eq _ (i := 0) (j := 1)
      (prismInternalOneBoundary_face_zero P)

/-- The coherent functor-space edge of the second internal triangular face of a prism. -/
@[expose] def prismInternalOneCoherentEdge :
    Edge (funSpaceVertex (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 1 1) (squareDiagonal (prismOuterSquare P)))
      (funSpaceVertex (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 1 1)
          (squareLeft (prismTopSquare P) ≫ squareDiagonal (prismBottomSquare P))) :=
  coherentNerveTriangleFunctorEdge (prismInternalOneBoundary P)
    (prismInternalOneBoundary_face_two P) (prismInternalOneBoundary_face_zero P)
    (prismInternalOneBoundary_face_one P) (prismInternalOneFiller P)
    (prismInternalOneData P).hEnd (prismInternalOneData P).hsrc (prismInternalOneData P).htgt

/-- The second internal coherent edge is invertible in the homotopy category. -/
theorem prismInternalOneCoherentEdge_isIso :
    IsIso (homMk (prismInternalOneCoherentEdge P)) :=
  isIso_homMk_coherentNerveTriangleFunctorEdge (prismInternalOneBoundary P)
    (prismInternalOneBoundary_face_two P) (prismInternalOneBoundary_face_zero P)
    (prismInternalOneBoundary_face_one P) (prismInternalOneFiller P)
    (prismInternalOneData P).hEnd (prismInternalOneData P).hsrc (prismInternalOneData P).htgt

/-- The comparison isomorphism of the second internal triangular face of a prism. -/
@[expose] def prismInternalOneComparison :
    mapHomotopyCategory (squareDiagonal (prismOuterSquare P)) ≅
      mapHomotopyCategory (squareLeft (prismTopSquare P) ≫ squareDiagonal (prismBottomSquare P)) :=
  natIsoOfFunSpaceEdge (prismInternalOneCoherentEdge P) (prismInternalOneCoherentEdge_isIso P)
set_option backward.isDefEq.respectTransparency false in
/-- Vertex 0 of prism tetrahedron 0, identified with its shared square corner. -/
theorem prismTetrahedron_zero_vertex_zero :
    tetraCat ((boundary 3).ι ≫ prismTetrahedronLarge P 0) 0 = squareCornerCat (prismTopSquare P) 0 0 := by
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 0
  have h := tetraVertex_eq_of_boundaryObj_face
    (C := squareCornerCat (prismTopSquare P) 0 0) B 3 0 (by
      have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B = squareUpperBoundary (prismTopSquare P) := by
        dsimp only [B]
        rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
          (prismTetrahedronLarge P 0), boundary.ι_ι]
        rw [δ_three_prismTetrahedronLarge_zero P]
        rfl
      rw [hb]
      exact catInfinity.boundaryObj_eq _ (i := 2) (j := 0) (squareUpperBoundary_face_two (prismTopSquare P)))
  simpa using h
set_option backward.isDefEq.respectTransparency false in
/-- Vertex 3 of prism tetrahedron 0, identified with its shared square corner. -/
theorem prismTetrahedron_zero_vertex_three :
    tetraCat ((boundary 3).ι ≫ prismTetrahedronLarge P 0) 3 = squareCornerCat (prismOuterSquare P) 1 1 := by
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 0
  have h := tetraVertex_eq_of_boundaryObj_face
    (C := squareCornerCat (prismOuterSquare P) 1 1) B 0 2 (by
      have hb : (boundary 2).ι ≫ boundary.ι 0 ≫ B = prismRightSideBoundary P := by
        dsimp only [B]
        rw [← Category.assoc (boundary.ι 0) (boundary 3).ι
          (prismTetrahedronLarge P 0), boundary.ι_ι]
        rw [δ_zero_prismTetrahedronLarge_zero P]
        rfl
      rw [hb]
      exact catInfinity.boundaryObj_eq _ (i := 1) (j := 1) (prismRightSideBoundary_face_one P))
  simpa using h
set_option backward.isDefEq.respectTransparency false in
/-- Vertex 0 of prism tetrahedron 1, identified with its shared square corner. -/
theorem prismTetrahedron_one_vertex_zero :
    tetraCat ((boundary 3).ι ≫ prismTetrahedronLarge P 1) 0 = squareCornerCat (prismTopSquare P) 0 0 := by
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 1
  have h := tetraVertex_eq_of_boundaryObj_face
    (C := squareCornerCat (prismTopSquare P) 0 0) B 3 0 (by
      have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B = squareLowerBoundary (prismTopSquare P) := by
        dsimp only [B]
        rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
          (prismTetrahedronLarge P 1), boundary.ι_ι]
        rw [δ_three_prismTetrahedronLarge_one P]
        rfl
      rw [hb]
      exact catInfinity.boundaryObj_eq _ (i := 2) (j := 0) (squareLowerBoundary_face_two (prismTopSquare P)))
  simpa using h
set_option backward.isDefEq.respectTransparency false in
/-- Vertex 3 of prism tetrahedron 1, identified with its shared square corner. -/
theorem prismTetrahedron_one_vertex_three :
    tetraCat ((boundary 3).ι ≫ prismTetrahedronLarge P 1) 3 = squareCornerCat (prismBottomSquare P) 1 1 := by
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 1
  have h := tetraVertex_eq_of_boundaryObj_face
    (C := squareCornerCat (prismBottomSquare P) 1 1) B 0 2 (by
      have hb : (boundary 2).ι ≫ boundary.ι 0 ≫ B = squareUpperBoundary (prismBottomSquare P) := by
        dsimp only [B]
        rw [← Category.assoc (boundary.ι 0) (boundary 3).ι
          (prismTetrahedronLarge P 1), boundary.ι_ι]
        rw [δ_zero_prismTetrahedronLarge_one P]
        rfl
      rw [hb]
      exact catInfinity.boundaryObj_eq _ (i := 0) (j := 1) (squareUpperBoundary_face_zero (prismBottomSquare P)))
  simpa using h
set_option backward.isDefEq.respectTransparency false in
/-- Vertex 0 of prism tetrahedron 2, identified with its shared square corner. -/
theorem prismTetrahedron_two_vertex_zero :
    tetraCat ((boundary 3).ι ≫ prismTetrahedronLarge P 2) 0 = squareCornerCat (prismTopSquare P) 0 0 := by
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 2
  have h := tetraVertex_eq_of_boundaryObj_face
    (C := squareCornerCat (prismTopSquare P) 0 0) B 3 0 (by
      have hb : (boundary 2).ι ≫ boundary.ι 3 ≫ B = prismLeftSideBoundary P := by
        dsimp only [B]
        rw [← Category.assoc (boundary.ι 3) (boundary 3).ι
          (prismTetrahedronLarge P 2), boundary.ι_ι]
        rw [δ_three_prismTetrahedronLarge_two P]
        rfl
      rw [hb]
      exact catInfinity.boundaryObj_eq _ (i := 2) (j := 0) (prismLeftSideBoundary_face_two P))
  simpa using h
set_option backward.isDefEq.respectTransparency false in
/-- Vertex 3 of prism tetrahedron 2, identified with its shared square corner. -/
theorem prismTetrahedron_two_vertex_three :
    tetraCat ((boundary 3).ι ≫ prismTetrahedronLarge P 2) 3 = squareCornerCat (prismBottomSquare P) 1 1 := by
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 2
  have h := tetraVertex_eq_of_boundaryObj_face
    (C := squareCornerCat (prismBottomSquare P) 1 1) B 0 2 (by
      have hb : (boundary 2).ι ≫ boundary.ι 0 ≫ B = squareLowerBoundary (prismBottomSquare P) := by
        dsimp only [B]
        rw [← Category.assoc (boundary.ι 0) (boundary 3).ι
          (prismTetrahedronLarge P 2), boundary.ι_ι]
        rw [δ_zero_prismTetrahedronLarge_two P]
        rfl
      rw [hb]
      exact catInfinity.boundaryObj_eq _ (i := 0) (j := 1) (squareLowerBoundary_face_zero (prismBottomSquare P)))
  simpa using h
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A whiskering side of prism tetrahedron 0 identifies its canonical comparison. -/
theorem prismTetrahedron_zero_exists_comparison_zero_one :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 0
    let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 0)
    ∀ (hx : tetraCat B 0 = (squareCornerCat (prismTopSquare P) 0 0))
      (hz : tetraCat B 3 = (squareCornerCat (prismOuterSquare P) 1 1)),
    ∃ (hf₀ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz
        (tetraSquareFunctor₁ B) = _)
      (hf₁ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz
        (tetraSquareFunctor₃ B) = _),
      TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIsoOfEq hf₀ hf₁
        (TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIso hx hz
          S.canonicalComparison₁₃) =
      natIsoOfFunSpaceEdge (funSpacePrecomposeEdge (squareTop (prismTopSquare P)) (prismRightSideCoherentEdge P)) (funSpacePrecomposeEdge_isIso _ _ (prismRightSideCoherentEdge_isIso P)) := by
  dsimp only
  intro hx hz
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 0
  let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 0)
  have htransfer := prismTetrahedron_zero_side_zero_one P
  change (coherentNerveTetrahedronSide B 0 1 ≫
      eqToHom (congrArg₂
        (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hz)) ≫
      catInfinity.homInclusion (squareCornerCat (prismTopSquare P) 0 0) (squareCornerCat (prismOuterSquare P) 1 1) = _ at htransfer
  exact S.exists_canonicalComparison₁₃_transport_eq_of_side₀₁ hx hz
    (funSpacePrecomposeEdge (squareTop (prismTopSquare P)) (prismRightSideCoherentEdge P)) (funSpacePrecomposeEdge_isIso _ _ (prismRightSideCoherentEdge_isIso P)) htransfer
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A whiskering side of prism tetrahedron 0 identifies its canonical comparison. -/
theorem prismTetrahedron_zero_exists_comparison_one_one :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 0
    let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 0)
    ∀ (hx : tetraCat B 0 = (squareCornerCat (prismTopSquare P) 0 0))
      (hz : tetraCat B 3 = (squareCornerCat (prismOuterSquare P) 1 1)),
    ∃ (hf₀ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz
        (tetraSquareFunctor₂ B) = _)
      (hf₁ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz
        (tetraSquareFunctor₃ B) = _),
      TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIsoOfEq hf₀ hf₁
        (TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIso hx hz
          S.canonicalComparison₂₃) =
      natIsoOfFunSpaceEdge (funSpacePostcomposeEdge (prismRightBottomFunctor P) (squareUpperCoherentEdge (prismTopSquare P))) (funSpacePostcomposeEdge_isIso _ _ (squareUpperCoherentEdge_isIso (prismTopSquare P))) := by
  dsimp only
  intro hx hz
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 0
  let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 0)
  have htransfer := prismTetrahedron_zero_side_one_one P
  change (coherentNerveTetrahedronSide B 1 1 ≫
      eqToHom (congrArg₂
        (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hz)) ≫
      catInfinity.homInclusion (squareCornerCat (prismTopSquare P) 0 0) (squareCornerCat (prismOuterSquare P) 1 1) = _ at htransfer
  exact S.exists_canonicalComparison₂₃_transport_eq_of_side₁₁ hx hz
    (funSpacePostcomposeEdge (prismRightBottomFunctor P) (squareUpperCoherentEdge (prismTopSquare P))) (funSpacePostcomposeEdge_isIso _ _ (squareUpperCoherentEdge_isIso (prismTopSquare P))) htransfer
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A whiskering side of prism tetrahedron 1 identifies its canonical comparison. -/
theorem prismTetrahedron_one_exists_comparison_zero_one :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 1
    let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 1)
    ∀ (hx : tetraCat B 0 = (squareCornerCat (prismTopSquare P) 0 0))
      (hz : tetraCat B 3 = (squareCornerCat (prismBottomSquare P) 1 1)),
    ∃ (hf₀ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz
        (tetraSquareFunctor₁ B) = _)
      (hf₁ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz
        (tetraSquareFunctor₃ B) = _),
      TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIsoOfEq hf₀ hf₁
        (TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIso hx hz
          S.canonicalComparison₁₃) =
      natIsoOfFunSpaceEdge (funSpacePrecomposeEdge (squareLeft (prismTopSquare P)) (squareUpperCoherentEdge (prismBottomSquare P))) (funSpacePrecomposeEdge_isIso _ _ (squareUpperCoherentEdge_isIso (prismBottomSquare P))) := by
  dsimp only
  intro hx hz
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 1
  let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 1)
  have htransfer := prismTetrahedron_one_side_zero_one P
  change (coherentNerveTetrahedronSide B 0 1 ≫
      eqToHom (congrArg₂
        (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hz)) ≫
      catInfinity.homInclusion (squareCornerCat (prismTopSquare P) 0 0) (squareCornerCat (prismBottomSquare P) 1 1) = _ at htransfer
  exact S.exists_canonicalComparison₁₃_transport_eq_of_side₀₁ hx hz
    (funSpacePrecomposeEdge (squareLeft (prismTopSquare P)) (squareUpperCoherentEdge (prismBottomSquare P))) (funSpacePrecomposeEdge_isIso _ _ (squareUpperCoherentEdge_isIso (prismBottomSquare P))) htransfer
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A whiskering side of prism tetrahedron 1 identifies its canonical comparison. -/
theorem prismTetrahedron_one_exists_comparison_one_one :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 1
    let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 1)
    ∀ (hx : tetraCat B 0 = (squareCornerCat (prismTopSquare P) 0 0))
      (hz : tetraCat B 3 = (squareCornerCat (prismBottomSquare P) 1 1)),
    ∃ (hf₀ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz
        (tetraSquareFunctor₂ B) = _)
      (hf₁ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz
        (tetraSquareFunctor₃ B) = _),
      TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIsoOfEq hf₀ hf₁
        (TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIso hx hz
          S.canonicalComparison₂₃) =
      natIsoOfFunSpaceEdge (funSpacePostcomposeEdge (squareRight (prismBottomSquare P)) (squareLowerCoherentEdge (prismTopSquare P))) (funSpacePostcomposeEdge_isIso _ _ (squareLowerCoherentEdge_isIso (prismTopSquare P))) := by
  dsimp only
  intro hx hz
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 1
  let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 1)
  have htransfer := prismTetrahedron_one_side_one_one P
  change (coherentNerveTetrahedronSide B 1 1 ≫
      eqToHom (congrArg₂
        (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hz)) ≫
      catInfinity.homInclusion (squareCornerCat (prismTopSquare P) 0 0) (squareCornerCat (prismBottomSquare P) 1 1) = _ at htransfer
  exact S.exists_canonicalComparison₂₃_transport_eq_of_side₁₁ hx hz
    (funSpacePostcomposeEdge (squareRight (prismBottomSquare P)) (squareLowerCoherentEdge (prismTopSquare P))) (funSpacePostcomposeEdge_isIso _ _ (squareLowerCoherentEdge_isIso (prismTopSquare P))) htransfer
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A whiskering side of prism tetrahedron 2 identifies its canonical comparison. -/
theorem prismTetrahedron_two_exists_comparison_zero_one :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 2
    let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 2)
    ∀ (hx : tetraCat B 0 = (squareCornerCat (prismTopSquare P) 0 0))
      (hz : tetraCat B 3 = (squareCornerCat (prismBottomSquare P) 1 1)),
    ∃ (hf₀ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz
        (tetraSquareFunctor₁ B) = _)
      (hf₁ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz
        (tetraSquareFunctor₃ B) = _),
      TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIsoOfEq hf₀ hf₁
        (TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIso hx hz
          S.canonicalComparison₁₃) =
      natIsoOfFunSpaceEdge (funSpacePrecomposeEdge (squareLeft (prismTopSquare P)) (squareLowerCoherentEdge (prismBottomSquare P))) (funSpacePrecomposeEdge_isIso _ _ (squareLowerCoherentEdge_isIso (prismBottomSquare P))) := by
  dsimp only
  intro hx hz
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 2
  let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 2)
  have htransfer := prismTetrahedron_two_side_zero_one P
  change (coherentNerveTetrahedronSide B 0 1 ≫
      eqToHom (congrArg₂
        (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hz)) ≫
      catInfinity.homInclusion (squareCornerCat (prismTopSquare P) 0 0) (squareCornerCat (prismBottomSquare P) 1 1) = _ at htransfer
  exact S.exists_canonicalComparison₁₃_transport_eq_of_side₀₁ hx hz
    (funSpacePrecomposeEdge (squareLeft (prismTopSquare P)) (squareLowerCoherentEdge (prismBottomSquare P))) (funSpacePrecomposeEdge_isIso _ _ (squareLowerCoherentEdge_isIso (prismBottomSquare P))) htransfer
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A whiskering side of prism tetrahedron 2 identifies its canonical comparison. -/
theorem prismTetrahedron_two_exists_comparison_one_one :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 2
    let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 2)
    ∀ (hx : tetraCat B 0 = (squareCornerCat (prismTopSquare P) 0 0))
      (hz : tetraCat B 3 = (squareCornerCat (prismBottomSquare P) 1 1)),
    ∃ (hf₀ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz
        (tetraSquareFunctor₂ B) = _)
      (hf₁ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz
        (tetraSquareFunctor₃ B) = _),
      TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIsoOfEq hf₀ hf₁
        (TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIso hx hz
          S.canonicalComparison₂₃) =
      natIsoOfFunSpaceEdge (funSpacePostcomposeEdge (squareBottom (prismBottomSquare P)) (prismLeftSideCoherentEdge P)) (funSpacePostcomposeEdge_isIso _ _ (prismLeftSideCoherentEdge_isIso P)) := by
  dsimp only
  intro hx hz
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 2
  let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 2)
  have htransfer := prismTetrahedron_two_side_one_one P
  change (coherentNerveTetrahedronSide B 1 1 ≫
      eqToHom (congrArg₂
        (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hz)) ≫
      catInfinity.homInclusion (squareCornerCat (prismTopSquare P) 0 0) (squareCornerCat (prismBottomSquare P) 1 1) = _ at htransfer
  exact S.exists_canonicalComparison₂₃_transport_eq_of_side₁₁ hx hz
    (funSpacePostcomposeEdge (squareBottom (prismBottomSquare P)) (prismLeftSideCoherentEdge P)) (funSpacePostcomposeEdge_isIso _ _ (prismLeftSideCoherentEdge_isIso P)) htransfer
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first internal side of the first prism tetrahedron maps to the first internal coherent
edge. -/
theorem prismTetrahedron_zero_side_zero_zero :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 0
    let _t := prismInternalZeroFiller P
    let _data := prismInternalZeroData P
    let hx : tetraVertex B 0 = squareCornerCat (prismTopSquare P) 0 0 :=
      prismTetrahedron_zero_vertex_zero P

    let hz : tetraVertex B 3 = squareCornerCat (prismOuterSquare P) 1 1 :=
      prismTetrahedron_zero_vertex_three P
    (coherentNerveTetrahedronSide B 0 0 ≫
        eqToHom (congrArg₂ (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hz)) ≫
      catInfinity.homInclusion (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 1 1) =
    SSet.yonedaEquiv.symm (prismInternalZeroCoherentEdge P).edge := by
  dsimp only
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 0
  let t := prismInternalZeroFiller P
  let data := prismInternalZeroData P
  let hx : tetraVertex B 0 = squareCornerCat (prismTopSquare P) 0 0 :=
    prismTetrahedron_zero_vertex_zero P

  let hz : tetraVertex B 3 = squareCornerCat (prismOuterSquare P) 1 1 :=
    prismTetrahedron_zero_vertex_three P
  let ha := (coherentNerveTriangleEndpoint_data (prismInternalZeroBoundary P) data).1
  let hc := (coherentNerveTriangleEndpoint_data (prismInternalZeroBoundary P) data).2
  let ht : boundary.ι 1 ≫ B = t.val := by
    dsimp only [B, t, prismInternalZeroBoundary, prismInternalZeroLarge,
      prismInternalZeroSimplex]
    rw [← Category.assoc, boundary.ι_ι]
    rfl
  rw [coherentNerveTetrahedronSide_zero_zero_eq]
  unfold prismInternalZeroCoherentEdge
  have hpath := tetraTrianglePath_to_edge_at _ 1 t ht hx hz data.hEnd ha hc
  rw [hpath,
    coherentNerveTriangleFunctorEdge_eq_edgeMapAt (prismInternalZeroBoundary P)
      (prismInternalZeroBoundary_face_two P) (prismInternalZeroBoundary_face_zero P)
      (prismInternalZeroBoundary_face_one P) t data]
  apply SSet.yonedaEquiv.injective
  rfl
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first internal side of the second prism tetrahedron maps to the same internal coherent
edge. -/
theorem prismTetrahedron_one_side_zero_zero :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 1
    let _t := prismInternalZeroFiller P
    let _data := prismInternalZeroData P
    let hx : tetraVertex B 0 = squareCornerCat (prismTopSquare P) 0 0 :=
      prismTetrahedron_one_vertex_zero P
    let hz : tetraVertex B 3 = squareCornerCat (prismOuterSquare P) 1 1 :=
      (prismTetrahedron_one_vertex_three P).trans
        (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismBottomSquare_one P 1))
    (coherentNerveTetrahedronSide B 0 0 ≫
        eqToHom (congrArg₂ (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hz)) ≫
      catInfinity.homInclusion (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 1 1) =
    SSet.yonedaEquiv.symm (prismInternalZeroCoherentEdge P).edge := by
  dsimp only
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 1
  let t := prismInternalZeroFiller P
  let data := prismInternalZeroData P
  let hx : tetraVertex B 0 = squareCornerCat (prismTopSquare P) 0 0 :=
    prismTetrahedron_one_vertex_zero P
  let hz : tetraVertex B 3 = squareCornerCat (prismOuterSquare P) 1 1 :=
    (prismTetrahedron_one_vertex_three P).trans
      (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismBottomSquare_one P 1))
  let ha := (coherentNerveTriangleEndpoint_data (prismInternalZeroBoundary P) data).1
  let hc := (coherentNerveTriangleEndpoint_data (prismInternalZeroBoundary P) data).2
  let ht : boundary.ι 1 ≫ B = t.val := by
    dsimp only [B, t, prismInternalZeroBoundary, prismInternalZeroLarge,
      prismInternalZeroSimplex]
    rw [← Category.assoc, boundary.ι_ι]
    exact (δ_one_prismTetrahedronLarge_zero_eq_one P).symm
  rw [coherentNerveTetrahedronSide_zero_zero_eq]
  unfold prismInternalZeroCoherentEdge
  have hpath := tetraTrianglePath_to_edge_at _ 1 t ht hx hz data.hEnd ha hc
  rw [hpath,
    coherentNerveTriangleFunctorEdge_eq_edgeMapAt (prismInternalZeroBoundary P)
      (prismInternalZeroBoundary_face_two P) (prismInternalZeroBoundary_face_zero P)
      (prismInternalZeroBoundary_face_one P) t data]
  apply SSet.yonedaEquiv.injective
  rfl
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first tetrahedron's first internal comparison is the canonical internal comparison. -/
theorem prismTetrahedron_zero_internalComparison_zero_zero :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 0
    let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 0)
    let hx := prismTetrahedron_zero_vertex_zero P
    let hz := prismTetrahedron_zero_vertex_three P
    ∃ (hf₀ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz (tetraSquareFunctor₀ B) = _)
      (hf₂ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz (tetraSquareFunctor₂ B) = _),
      TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIsoOfEq hf₀ hf₂
        (TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIso hx hz
          S.canonicalComparison₀₂) = prismInternalZeroComparison P := by
  dsimp only
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 0
  let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 0)
  let hx := prismTetrahedron_zero_vertex_zero P
  let hz := prismTetrahedron_zero_vertex_three P
  have htransfer := prismTetrahedron_zero_side_zero_zero P
  dsimp only at htransfer
  exact S.exists_canonicalComparison₀₂_transport_eq_of_side₀₀ hx hz
    (prismInternalZeroCoherentEdge P) (prismInternalZeroCoherentEdge_isIso P) htransfer

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The second tetrahedron's first internal comparison is the same canonical internal comparison. -/
theorem prismTetrahedron_one_internalComparison_zero_zero :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 1
    let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 1)
    let hx := prismTetrahedron_one_vertex_zero P
    let hz := (prismTetrahedron_one_vertex_three P).trans
      (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismBottomSquare_one P 1))
    ∃ (hf₀ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz (tetraSquareFunctor₀ B) = _)
      (hf₂ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz (tetraSquareFunctor₂ B) = _),
      TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIsoOfEq hf₀ hf₂
        (TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIso hx hz
          S.canonicalComparison₀₂) = prismInternalZeroComparison P := by
  dsimp only
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 1
  let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 1)
  let hx := prismTetrahedron_one_vertex_zero P
  let hz := (prismTetrahedron_one_vertex_three P).trans
    (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismBottomSquare_one P 1))
  have htransfer := prismTetrahedron_one_side_zero_zero P
  dsimp only at htransfer
  exact S.exists_canonicalComparison₀₂_transport_eq_of_side₀₀ hx hz
    (prismInternalZeroCoherentEdge P) (prismInternalZeroCoherentEdge_isIso P) htransfer
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The second internal side of the second prism tetrahedron maps to the second internal coherent
edge. -/
theorem prismTetrahedron_one_side_one_zero :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 1
    let _t := prismInternalOneFiller P
    let _data := prismInternalOneData P
    let hx : tetraVertex B 0 = squareCornerCat (prismTopSquare P) 0 0 :=
      prismTetrahedron_one_vertex_zero P
    let hz : tetraVertex B 3 = squareCornerCat (prismOuterSquare P) 1 1 :=
      (prismTetrahedron_one_vertex_three P).trans
        (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismBottomSquare_one P 1))
    (coherentNerveTetrahedronSide B 1 0 ≫
        eqToHom (congrArg₂ (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hz)) ≫
      catInfinity.homInclusion (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 1 1) =
    SSet.yonedaEquiv.symm (prismInternalOneCoherentEdge P).edge := by
  dsimp only
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 1
  let t := prismInternalOneFiller P
  let data := prismInternalOneData P
  let hx : tetraVertex B 0 = squareCornerCat (prismTopSquare P) 0 0 :=
    prismTetrahedron_one_vertex_zero P
  let hz : tetraVertex B 3 = squareCornerCat (prismOuterSquare P) 1 1 :=
    (prismTetrahedron_one_vertex_three P).trans
      (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismBottomSquare_one P 1))
  let ha := (coherentNerveTriangleEndpoint_data (prismInternalOneBoundary P) data).1
  let hc := (coherentNerveTriangleEndpoint_data (prismInternalOneBoundary P) data).2
  let ht : boundary.ι 2 ≫ B = t.val := by
    dsimp only [B, t, prismInternalOneBoundary, prismInternalOneLarge,
      prismInternalOneSimplex]
    rw [← Category.assoc, boundary.ι_ι]
    rfl
  rw [coherentNerveTetrahedronSide_one_zero_eq]
  unfold prismInternalOneCoherentEdge
  have hpath := tetraTrianglePath_to_edge_at _ 2 t ht hx hz data.hEnd ha hc
  rw [hpath,
    coherentNerveTriangleFunctorEdge_eq_edgeMapAt (prismInternalOneBoundary P)
      (prismInternalOneBoundary_face_two P) (prismInternalOneBoundary_face_zero P)
      (prismInternalOneBoundary_face_one P) t data]
  apply SSet.yonedaEquiv.injective
  rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The second internal side of the last prism tetrahedron maps to the same internal coherent
edge. -/
theorem prismTetrahedron_two_side_one_zero :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 2
    let _t := prismInternalOneFiller P
    let _data := prismInternalOneData P
    let hx : tetraVertex B 0 = squareCornerCat (prismTopSquare P) 0 0 :=
      prismTetrahedron_two_vertex_zero P
    let hz : tetraVertex B 3 = squareCornerCat (prismOuterSquare P) 1 1 :=
      (prismTetrahedron_two_vertex_three P).trans
        (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismBottomSquare_one P 1))
    (coherentNerveTetrahedronSide B 1 0 ≫
        eqToHom (congrArg₂ (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hz)) ≫
      catInfinity.homInclusion (squareCornerCat (prismTopSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 1 1) =
    SSet.yonedaEquiv.symm (prismInternalOneCoherentEdge P).edge := by
  dsimp only
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 2
  let t := prismInternalOneFiller P
  let data := prismInternalOneData P
  let hx : tetraVertex B 0 = squareCornerCat (prismTopSquare P) 0 0 :=
    prismTetrahedron_two_vertex_zero P
  let hz : tetraVertex B 3 = squareCornerCat (prismOuterSquare P) 1 1 :=
    (prismTetrahedron_two_vertex_three P).trans
      (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismBottomSquare_one P 1))
  let ha := (coherentNerveTriangleEndpoint_data (prismInternalOneBoundary P) data).1
  let hc := (coherentNerveTriangleEndpoint_data (prismInternalOneBoundary P) data).2
  let ht : boundary.ι 2 ≫ B = t.val := by
    dsimp only [B, t, prismInternalOneBoundary, prismInternalOneLarge,
      prismInternalOneSimplex]
    rw [← Category.assoc, boundary.ι_ι]
    exact (δ_two_prismTetrahedronLarge_one_eq_two P).symm
  rw [coherentNerveTetrahedronSide_one_zero_eq]
  unfold prismInternalOneCoherentEdge
  have hpath := tetraTrianglePath_to_edge_at _ 2 t ht hx hz data.hEnd ha hc
  rw [hpath,
    coherentNerveTriangleFunctorEdge_eq_edgeMapAt (prismInternalOneBoundary P)
      (prismInternalOneBoundary_face_two P) (prismInternalOneBoundary_face_zero P)
      (prismInternalOneBoundary_face_one P) t data]
  apply SSet.yonedaEquiv.injective
  rfl
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The second tetrahedron's second internal comparison is the canonical second internal
comparison. -/
theorem prismTetrahedron_one_internalComparison_one_zero :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 1
    let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 1)
    let hx := prismTetrahedron_one_vertex_zero P
    let hz := (prismTetrahedron_one_vertex_three P).trans
      (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismBottomSquare_one P 1))
    ∃ (hf₀ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz (tetraSquareFunctor₀ B) = _)
      (hf₁ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz (tetraSquareFunctor₁ B) = _),
      TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIsoOfEq hf₀ hf₁
        (TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIso hx hz
          S.canonicalComparison₀₁) = prismInternalOneComparison P := by
  dsimp only
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 1
  let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 1)
  let hx := prismTetrahedron_one_vertex_zero P
  let hz := (prismTetrahedron_one_vertex_three P).trans
    (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismBottomSquare_one P 1))
  have htransfer := prismTetrahedron_one_side_one_zero P
  dsimp only at htransfer
  exact S.exists_canonicalComparison₀₁_transport_eq_of_side₁₀ hx hz
    (prismInternalOneCoherentEdge P) (prismInternalOneCoherentEdge_isIso P) htransfer

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The last tetrahedron's second internal comparison is the same canonical second internal
comparison. -/
theorem prismTetrahedron_two_internalComparison_one_zero :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 2
    let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 2)
    let hx := prismTetrahedron_two_vertex_zero P
    let hz := (prismTetrahedron_two_vertex_three P).trans
      (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismBottomSquare_one P 1))
    ∃ (hf₀ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz (tetraSquareFunctor₀ B) = _)
      (hf₁ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz (tetraSquareFunctor₁ B) = _),
      TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIsoOfEq hf₀ hf₁
        (TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIso hx hz
          S.canonicalComparison₀₁) = prismInternalOneComparison P := by
  dsimp only
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 2
  let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 2)
  let hx := prismTetrahedron_two_vertex_zero P
  let hz := (prismTetrahedron_two_vertex_three P).trans
    (congrArg catInfinity.vertexEquiv (squareCornerVertex_prismBottomSquare_one P 1))
  have htransfer := prismTetrahedron_two_side_one_zero P
  dsimp only at htransfer
  exact S.exists_canonicalComparison₀₁_transport_eq_of_side₁₀ hx hz
    (prismInternalOneCoherentEdge P) (prismInternalOneCoherentEdge_isIso P) htransfer
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The outer upper side of the first prism tetrahedron identifies its canonical comparison. -/
theorem prismTetrahedron_zero_exists_comparison_one_zero :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 0
    let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 0)
    ∀ (hx : tetraCat B 0 = squareCornerCat (prismOuterSquare P) 0 0)
      (hz : tetraCat B 3 = squareCornerCat (prismOuterSquare P) 1 1),
    ∃ (hf₀ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz (tetraSquareFunctor₀ B) = _)
      (hf₁ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz (tetraSquareFunctor₁ B) = _),
      TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIsoOfEq hf₀ hf₁
        (TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIso hx hz
          S.canonicalComparison₀₁) =
      natIsoOfFunSpaceEdge (squareUpperCoherentEdge (prismOuterSquare P))
        (squareUpperCoherentEdge_isIso (prismOuterSquare P)) := by
  dsimp only
  intro hx hz
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 0
  let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 0)
  have htransfer := prismTetrahedron_zero_side_one_zero P
  change (coherentNerveTetrahedronSide B 1 0 ≫
      eqToHom (congrArg₂
        (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hz)) ≫
      catInfinity.homInclusion (squareCornerCat (prismOuterSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 1 1) = _ at htransfer
  exact S.exists_canonicalComparison₀₁_transport_eq_of_side₁₀ hx hz
    (squareUpperCoherentEdge (prismOuterSquare P))
    (squareUpperCoherentEdge_isIso (prismOuterSquare P)) htransfer

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The outer lower side of the last prism tetrahedron identifies its canonical comparison. -/
theorem prismTetrahedron_two_exists_comparison_zero_zero :
    let B := (boundary 3).ι ≫ prismTetrahedronLarge P 2
    let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 2)
    ∀ (hx : tetraCat B 0 = squareCornerCat (prismOuterSquare P) 0 0)
      (hz : tetraCat B 3 = squareCornerCat (prismOuterSquare P) 1 1),
    ∃ (hf₀ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz (tetraSquareFunctor₀ B) = _)
      (hf₂ : TetrahedronFunctorSpaceSquare.transportFunctor hx hz (tetraSquareFunctor₂ B) = _),
      TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIsoOfEq hf₀ hf₂
        (TetrahedronFunctorSpaceSquare.transportHomotopyCategoryIso hx hz
          S.canonicalComparison₀₂) =
      natIsoOfFunSpaceEdge (squareLowerCoherentEdge (prismOuterSquare P))
        (squareLowerCoherentEdge_isIso (prismOuterSquare P)) := by
  dsimp only
  intro hx hz
  let B := (boundary 3).ι ≫ prismTetrahedronLarge P 2
  let S := TetrahedronFunctorSpaceSquare.ofTetrahedron (prismTetrahedronLarge P 2)
  have htransfer := prismTetrahedron_two_side_zero_zero P
  change (coherentNerveTetrahedronSide B 0 0 ≫
      eqToHom (congrArg₂
        (fun v w : catInfinitySimplicial.{u + 1} ↦ v ⟶[SSet.{u + 2}] w) hx hz)) ≫
      catInfinity.homInclusion (squareCornerCat (prismOuterSquare P) 0 0)
        (squareCornerCat (prismOuterSquare P) 1 1) = _ at htransfer
  exact S.exists_canonicalComparison₀₂_transport_eq_of_side₀₀ hx hz
    (squareLowerCoherentEdge (prismOuterSquare P))
    (squareLowerCoherentEdge_isIso (prismOuterSquare P)) htransfer
end PrismFaces

section Transport

/-- The functor represented by a 1-simplex of `largeCatInfinity.{u}` only depends on the 1-simplex,
up to the identifications of the endpoints. -/
theorem edgeFunctor_eq_of_eq {e e' : (largeCatInfinity.{u}) _⦋1⦌} (h : e = e') :
    edgeFunctor e =
      eqToHom (congrArg (fun x ↦ vertexCarrier ((largeCatInfinity.{u}).δ 1 x)) h) ≫
        edgeFunctor e' ≫
        eqToHom (congrArg (fun x ↦ vertexCarrier ((largeCatInfinity.{u}).δ 0 x)) h).symm := by
  subst h
  simp

/-- Squares in `rTop.{u}` with the same top edge have the same top functor, up to the
identifications of their top corners. -/
theorem squareTop_eq_of_squareTopEdge_eq {σ σ' : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}}
    (h : squareTopEdge σ = squareTopEdge σ')
    (h₀ : squareCornerVertex σ 0 0 = squareCornerVertex σ' 0 0)
    (h₁ : squareCornerVertex σ 1 0 = squareCornerVertex σ' 1 0) :
    squareTop σ = eqToHom (congrArg vertexCarrier h₀) ≫ squareTop σ' ≫
      eqToHom (congrArg vertexCarrier h₁).symm := by
  unfold squareTop
  rw [edgeFunctor_eq_of_eq (congrArg (fun s ↦ SSet.yonedaEquiv (s ≫ rTop.ι)) h)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- A square in `rTop.{u}` whose bottom edge is the top edge of another square has its bottom
functor equal to the other top functor, up to the identifications of the corners. -/
theorem squareBottom_eq_of_squareBottomEdge_eq_squareTopEdge
    {σ σ' : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}}
    (h : squareBottomEdge σ = squareTopEdge σ')
    (h₀ : squareCornerVertex σ 0 1 = squareCornerVertex σ' 0 0)
    (h₁ : squareCornerVertex σ 1 1 = squareCornerVertex σ' 1 0) :
    squareBottom σ = eqToHom (congrArg vertexCarrier h₀) ≫ squareTop σ' ≫
      eqToHom (congrArg vertexCarrier h₁).symm := by
  unfold squareBottom squareTop
  rw [edgeFunctor_eq_of_eq (congrArg (fun s ↦ SSet.yonedaEquiv (s ≫ rTop.ι)) h)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Squares in `rTop.{u}` with the same bottom edge have the same bottom functor, up to the
identifications of their bottom corners. -/
theorem squareBottom_eq_of_squareBottomEdge_eq {σ σ' : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}}
    (h : squareBottomEdge σ = squareBottomEdge σ')
    (h₀ : squareCornerVertex σ 0 1 = squareCornerVertex σ' 0 1)
    (h₁ : squareCornerVertex σ 1 1 = squareCornerVertex σ' 1 1) :
    squareBottom σ = eqToHom (congrArg vertexCarrier h₀) ≫ squareBottom σ' ≫
      eqToHom (congrArg vertexCarrier h₁).symm := by
  unfold squareBottom
  rw [edgeFunctor_eq_of_eq (congrArg (fun s ↦ SSet.yonedaEquiv (s ≫ rTop.ι)) h)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Equality-induced identifications of source and target transport a functor to an explicit
isomorphism on homotopy categories. -/
def homotopyCategoryIsoOfEqToHom {X X' Y Y' : SSet.{u + 1}}
    (hX : X = X') (hY : Y = Y') (F : X ⟶ Y) (G : X' ⟶ Y')
    (hF : F = eqToHom hX ≫ G ≫ eqToHom hY.symm) :
    mapHomotopyCategory F ⋙ homotopyCategoryEqToHom hY ≅
      homotopyCategoryEqToHom hX ⋙ mapHomotopyCategory G := by
  subst hX
  subst hY
  simp only [homotopyCategoryEqToHom_refl, eqToHom_refl,
    Category.comp_id, Category.id_comp] at hF ⊢
  subst F
  exact Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm
/-- Equality-induced identifications of source and target transport a functor to an isomorphic
functor on homotopy categories. -/
theorem nonempty_homotopyCategory_iso_of_eqToHom {X X' Y Y' : SSet.{u + 1}}
    (hX : X = X') (hY : Y = Y') (F : X ⟶ Y) (G : X' ⟶ Y')
    (hF : F = eqToHom hX ≫ G ≫ eqToHom hY.symm) :
    Nonempty (mapHomotopyCategory F ⋙ homotopyCategoryEqToHom hY ≅
      homotopyCategoryEqToHom hX ⋙ mapHomotopyCategory G) := by
  subst hX
  subst hY
  simp only [homotopyCategoryEqToHom_refl, eqToHom_refl,
    Category.comp_id, Category.id_comp] at hF ⊢
  subst F
  exact ⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm⟩
/-- A functor `F` that agrees with `G` up to equalities of source and target becomes, on homotopy
categories, isomorphic to `G` along equivalences of homotopy categories. -/
theorem exists_isEquivalence_mapHomotopyCategory_iso {X X' Y Y' : SSet.{u + 1}}
    (hX : X = X') (hY : Y = Y') (F : X ⟶ Y) (G : X' ⟶ Y')
    (hF : F = eqToHom hX ≫ G ≫ eqToHom hY.symm) :
    ∃ (e₀ : X.HomotopyCategory ⥤ X'.HomotopyCategory)
      (e₁ : Y.HomotopyCategory ⥤ Y'.HomotopyCategory),
      e₀.IsEquivalence ∧ e₁.IsEquivalence ∧
        Nonempty (mapHomotopyCategory F ⋙ e₁ ≅ e₀ ⋙ mapHomotopyCategory G) := by
  subst hX hY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hF
  subst hF
  exact ⟨𝟭 _, 𝟭 _, inferInstance, inferInstance,
    ⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm⟩⟩

end Transport

section PrismTransport

variable (P : (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u})
/-- The canonical homotopy-category identifications of the shared prism corners. -/
@[expose] def prismE00 :
    (squareCorner (prismOuterSquare P) 0 0).HomotopyCategory ⥤
      (squareCorner (prismTopSquare P) 0 0).HomotopyCategory :=
  homotopyCategoryEqToHom (congrArg vertexCarrier (squareCornerVertex_prismOuterSquare_zero P 0))

@[expose] def prismE10 :
    (squareCorner (prismOuterSquare P) 1 0).HomotopyCategory ⥤
      (squareCorner (prismTopSquare P) 1 0).HomotopyCategory :=
  homotopyCategoryEqToHom (congrArg vertexCarrier (squareCornerVertex_prismOuterSquare_zero P 1))

@[expose] def prismE01 :
    (squareCorner (prismTopSquare P) 0 1).HomotopyCategory ⥤
      (squareCorner (prismBottomSquare P) 0 0).HomotopyCategory :=
  homotopyCategoryEqToHom (congrArg vertexCarrier (squareCornerVertex_prismTopSquare_one P 0))

@[expose] def prismE11 :
    (squareCorner (prismTopSquare P) 1 1).HomotopyCategory ⥤
      (squareCorner (prismBottomSquare P) 1 0).HomotopyCategory :=
  homotopyCategoryEqToHom (congrArg vertexCarrier (squareCornerVertex_prismTopSquare_one P 1))

@[expose] def prismF01 :
    (squareCorner (prismBottomSquare P) 0 1).HomotopyCategory ⥤
      (squareCorner (prismOuterSquare P) 0 1).HomotopyCategory :=
  homotopyCategoryEqToHom (congrArg vertexCarrier (squareCornerVertex_prismBottomSquare_one P 0))

@[expose] def prismF11 :
    (squareCorner (prismBottomSquare P) 1 1).HomotopyCategory ⥤
      (squareCorner (prismOuterSquare P) 1 1).HomotopyCategory :=
  homotopyCategoryEqToHom (congrArg vertexCarrier (squareCornerVertex_prismBottomSquare_one P 1))

/-- The data `e₀₀, e₁₀, τ₀` of `IsCoherentToposPrism`: the top functor of the outer square of a
prism agrees with that of its upper square along equivalences of homotopy categories. -/
theorem exists_prism_τ₀ :
    ∃ (e₀₀ : (squareCorner (prismOuterSquare P) 0 0).HomotopyCategory ⥤
        (squareCorner (prismTopSquare P) 0 0).HomotopyCategory)
      (e₁₀ : (squareCorner (prismOuterSquare P) 1 0).HomotopyCategory ⥤
        (squareCorner (prismTopSquare P) 1 0).HomotopyCategory),
      e₀₀.IsEquivalence ∧ e₁₀.IsEquivalence ∧
        Nonempty (mapHomotopyCategory (squareTop (prismOuterSquare P)) ⋙ e₁₀ ≅
          e₀₀ ⋙ mapHomotopyCategory (squareTop (prismTopSquare P))) :=
  exists_isEquivalence_mapHomotopyCategory_iso
    (congrArg vertexCarrier (squareCornerVertex_prismOuterSquare_zero P 0))
    (congrArg vertexCarrier (squareCornerVertex_prismOuterSquare_zero P 1)) _ _
    (squareTop_eq_of_squareTopEdge_eq (squareTopEdge_prismOuterSquare P)
      (squareCornerVertex_prismOuterSquare_zero P 0)
      (squareCornerVertex_prismOuterSquare_zero P 1))

/-- The data `e₀₁, e₁₁, τ₁` of `IsCoherentToposPrism`: the bottom functor of the upper square of a
prism agrees with the top functor of its lower square along equivalences of homotopy
categories. -/
theorem exists_prism_τ₁ :
    ∃ (e₀₁ : (squareCorner (prismTopSquare P) 0 1).HomotopyCategory ⥤
        (squareCorner (prismBottomSquare P) 0 0).HomotopyCategory)
      (e₁₁ : (squareCorner (prismTopSquare P) 1 1).HomotopyCategory ⥤
        (squareCorner (prismBottomSquare P) 1 0).HomotopyCategory),
      e₀₁.IsEquivalence ∧ e₁₁.IsEquivalence ∧
        Nonempty (mapHomotopyCategory (squareBottom (prismTopSquare P)) ⋙ e₁₁ ≅
          e₀₁ ⋙ mapHomotopyCategory (squareTop (prismBottomSquare P))) :=
  exists_isEquivalence_mapHomotopyCategory_iso
    (congrArg vertexCarrier (squareCornerVertex_prismTopSquare_one P 0))
    (congrArg vertexCarrier (squareCornerVertex_prismTopSquare_one P 1)) _ _
    (squareBottom_eq_of_squareBottomEdge_eq_squareTopEdge (squareBottomEdge_prismTopSquare P)
      (squareCornerVertex_prismTopSquare_one P 0)
      (squareCornerVertex_prismTopSquare_one P 1))

/-- The data `f₀₁, f₁₁, τ₂` of `IsCoherentToposPrism`: the bottom functor of the lower square of a
prism agrees with that of its outer square along equivalences of homotopy categories. -/
theorem exists_prism_τ₂ :
    ∃ (f₀₁ : (squareCorner (prismBottomSquare P) 0 1).HomotopyCategory ⥤
        (squareCorner (prismOuterSquare P) 0 1).HomotopyCategory)
      (f₁₁ : (squareCorner (prismBottomSquare P) 1 1).HomotopyCategory ⥤
        (squareCorner (prismOuterSquare P) 1 1).HomotopyCategory),
      f₀₁.IsEquivalence ∧ f₁₁.IsEquivalence ∧
        Nonempty (mapHomotopyCategory (squareBottom (prismBottomSquare P)) ⋙ f₁₁ ≅
          f₀₁ ⋙ mapHomotopyCategory (squareBottom (prismOuterSquare P))) :=
  exists_isEquivalence_mapHomotopyCategory_iso
    (congrArg vertexCarrier (squareCornerVertex_prismBottomSquare_one P 0))
    (congrArg vertexCarrier (squareCornerVertex_prismBottomSquare_one P 1)) _ _
    (squareBottom_eq_of_squareBottomEdge_eq (squareBottomEdge_prismBottomSquare P)
      (squareCornerVertex_prismBottomSquare_one P 0)
      (squareCornerVertex_prismBottomSquare_one P 1))

/-- The canonical identification of the shared top horizontal functors of a prism. -/
@[expose] def prismTau0 :
    mapHomotopyCategory (squareTop (prismOuterSquare P)) ⋙ prismE10 P ≅
      prismE00 P ⋙ mapHomotopyCategory (squareTop (prismTopSquare P)) :=
  homotopyCategoryIsoOfEqToHom
    (congrArg vertexCarrier (squareCornerVertex_prismOuterSquare_zero P 0))
    (congrArg vertexCarrier (squareCornerVertex_prismOuterSquare_zero P 1))
    (squareTop (prismOuterSquare P)) (squareTop (prismTopSquare P))
    (squareTop_eq_of_squareTopEdge_eq (squareTopEdge_prismOuterSquare P)
      (squareCornerVertex_prismOuterSquare_zero P 0)
      (squareCornerVertex_prismOuterSquare_zero P 1))

/-- The canonical identification of the shared middle horizontal functors of a prism. -/
@[expose] def prismTau1 :
    mapHomotopyCategory (squareBottom (prismTopSquare P)) ⋙ prismE11 P ≅
      prismE01 P ⋙ mapHomotopyCategory (squareTop (prismBottomSquare P)) :=
  homotopyCategoryIsoOfEqToHom
    (congrArg vertexCarrier (squareCornerVertex_prismTopSquare_one P 0))
    (congrArg vertexCarrier (squareCornerVertex_prismTopSquare_one P 1))
    (squareBottom (prismTopSquare P)) (squareTop (prismBottomSquare P))
    (squareBottom_eq_of_squareBottomEdge_eq_squareTopEdge (squareBottomEdge_prismTopSquare P)
      (squareCornerVertex_prismTopSquare_one P 0)
      (squareCornerVertex_prismTopSquare_one P 1))

/-- The canonical identification of the shared bottom horizontal functors of a prism. -/
@[expose] def prismTau2 :
    mapHomotopyCategory (squareBottom (prismBottomSquare P)) ⋙ prismF11 P ≅
      prismF01 P ⋙ mapHomotopyCategory (squareBottom (prismOuterSquare P)) :=
  homotopyCategoryIsoOfEqToHom
    (congrArg vertexCarrier (squareCornerVertex_prismBottomSquare_one P 0))
    (congrArg vertexCarrier (squareCornerVertex_prismBottomSquare_one P 1))
    (squareBottom (prismBottomSquare P)) (squareBottom (prismOuterSquare P))
    (squareBottom_eq_of_squareBottomEdge_eq (squareBottomEdge_prismBottomSquare P)
      (squareCornerVertex_prismBottomSquare_one P 0)
      (squareCornerVertex_prismBottomSquare_one P 1))
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The right vertical comparison of a prism, transported to the canonical shared-corner
identifications. -/
def prismAlpha :
    mapHomotopyCategory (squareRight (prismOuterSquare P)) ≅
      prismE10 P ⋙ (mapHomotopyCategory (squareRight (prismTopSquare P)) ⋙
        (prismE11 P ⋙ (mapHomotopyCategory (squareRight (prismBottomSquare P)) ⋙ prismF11 P))) := by
  let hOS := congrArg vertexCarrier (squareCornerVertex_prismOuterSquare_zero P 1)
  let E := homotopyCategoryEqToHom hOS
  let Einv := homotopyCategoryEqToHom hOS.symm
  have hOuter : mapHomotopyCategory (prismRightOuterFunctor P) =
      Einv ⋙ mapHomotopyCategory (squareRight (prismOuterSquare P)) := by
    unfold prismRightOuterFunctor
    rw [mapHomotopyCategory_comp, mapHomotopyCategory_eqToHom]
  have hBottom : mapHomotopyCategory (prismRightBottomFunctor P) =
      (prismE11 P ⋙ mapHomotopyCategory (squareRight (prismBottomSquare P))) ⋙ prismF11 P := by
    unfold prismRightBottomFunctor
    rw [mapHomotopyCategory_comp, mapHomotopyCategory_comp,
      mapHomotopyCategory_eqToHom, mapHomotopyCategory_eqToHom]
    rfl
  calc
    mapHomotopyCategory (squareRight (prismOuterSquare P)) ≅ E ⋙
        (Einv ⋙ mapHomotopyCategory (squareRight (prismOuterSquare P))) :=
      (Functor.leftUnitor _).symm ≪≫
        Functor.isoWhiskerRight (eqToIso (homotopyCategoryEqToHom_comp_symm hOS)).symm _ ≪≫
          Functor.associator E Einv _
    _ ≅ prismE10 P ⋙ (mapHomotopyCategory (squareRight (prismTopSquare P)) ⋙
        mapHomotopyCategory (prismRightBottomFunctor P)) := by
      rw [← hOuter]
      exact Functor.isoWhiskerLeft E (prismRightComparison P)
    _ ≅ prismE10 P ⋙ (mapHomotopyCategory (squareRight (prismTopSquare P)) ⋙
        (prismE11 P ⋙ (mapHomotopyCategory (squareRight (prismBottomSquare P)) ⋙ prismF11 P))) := by
      rw [hBottom]
      exact Functor.isoWhiskerLeft E
        (Functor.isoWhiskerLeft (mapHomotopyCategory (squareRight (prismTopSquare P)))
          (Functor.associator (prismE11 P)
            (mapHomotopyCategory (squareRight (prismBottomSquare P))) (prismF11 P)).symm)
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The left vertical comparison of a prism, transported to the canonical shared-corner
identifications. -/
def prismBeta :
    mapHomotopyCategory (squareLeft (prismOuterSquare P)) ≅
      prismE00 P ⋙ (mapHomotopyCategory (squareLeft (prismTopSquare P)) ⋙
        (prismE01 P ⋙ (mapHomotopyCategory (squareLeft (prismBottomSquare P)) ⋙ prismF01 P))) := by
  let hOS := congrArg vertexCarrier (squareCornerVertex_prismOuterSquare_zero P 0)
  let E := homotopyCategoryEqToHom hOS
  let Einv := homotopyCategoryEqToHom hOS.symm
  have hOuter : mapHomotopyCategory (prismLeftOuterFunctor P) =
      Einv ⋙ mapHomotopyCategory (squareLeft (prismOuterSquare P)) := by
    unfold prismLeftOuterFunctor
    rw [mapHomotopyCategory_comp, mapHomotopyCategory_eqToHom]
  have hBottom : mapHomotopyCategory (prismLeftBottomFunctor P) =
      (prismE01 P ⋙ mapHomotopyCategory (squareLeft (prismBottomSquare P))) ⋙ prismF01 P := by
    unfold prismLeftBottomFunctor
    rw [mapHomotopyCategory_comp, mapHomotopyCategory_comp,
      mapHomotopyCategory_eqToHom, mapHomotopyCategory_eqToHom]
    rfl
  calc
    mapHomotopyCategory (squareLeft (prismOuterSquare P)) ≅ E ⋙
        (Einv ⋙ mapHomotopyCategory (squareLeft (prismOuterSquare P))) :=
      (Functor.leftUnitor _).symm ≪≫
        Functor.isoWhiskerRight (eqToIso (homotopyCategoryEqToHom_comp_symm hOS)).symm _ ≪≫
          Functor.associator E Einv _
    _ ≅ prismE00 P ⋙ (mapHomotopyCategory (squareLeft (prismTopSquare P)) ⋙
        mapHomotopyCategory (prismLeftBottomFunctor P)) := by
      rw [← hOuter]
      exact Functor.isoWhiskerLeft E (prismLeftComparison P)
    _ ≅ prismE00 P ⋙ (mapHomotopyCategory (squareLeft (prismTopSquare P)) ⋙
        (prismE01 P ⋙ (mapHomotopyCategory (squareLeft (prismBottomSquare P)) ⋙ prismF01 P))) := by
      rw [hBottom]
      exact Functor.isoWhiskerLeft E
        (Functor.isoWhiskerLeft (mapHomotopyCategory (squareLeft (prismTopSquare P)))
          (Functor.associator (prismE01 P)
            (mapHomotopyCategory (squareLeft (prismBottomSquare P))) (prismF01 P)).symm)
end PrismTransport

/-! ### Grids in `rTop` -/

section Grid

variable (G : (Δ[2] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u})

/-- The upper rectangle (rows `0` and `1`) of a grid `G : Δ[2] ⊗ Δ[2] ⟶ rTop.{u}`. -/
@[expose] def gridTopRectangle : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
  ((Δ[2] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3)) ≫ G

/-- The lower rectangle (rows `1` and `2`) of a grid `G : Δ[2] ⊗ Δ[2] ⟶ rTop.{u}`. -/
@[expose] def gridBottomRectangle : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
  ((Δ[2] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)) ≫ G

/-- The outer rectangle (rows `0` and `2`) of a grid `G : Δ[2] ⊗ Δ[2] ⟶ rTop.{u}`. -/
@[expose] def gridOuterRectangle : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
  ((Δ[2] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ G

/-- The left prism (columns `0` and `1`) of a grid `G : Δ[2] ⊗ Δ[2] ⟶ rTop.{u}`. -/
@[expose] def gridLeftPrism : (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u} :=
  (stdSimplex.δ (2 : Fin 3) ▷ (Δ[2] : SSet.{u + 2})) ≫ G

private theorem leftSquareInclusion_comp_whiskerLeft (k : Fin 3) :
    leftSquareInclusion ≫ (((Δ[2] : SSet.{u + 2}) ◁ stdSimplex.δ k) ≫ G) =
      ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ k) ≫ gridLeftPrism G := by
  rw [leftSquareInclusion, tensorHom_id, gridLeftPrism, ← Category.assoc, ← Category.assoc,
    ← whisker_exchange]

theorem leftSquareInclusion_comp_gridTopRectangle :
    leftSquareInclusion ≫ gridTopRectangle G = prismTopSquare (gridLeftPrism G) :=
  leftSquareInclusion_comp_whiskerLeft G 2

theorem leftSquareInclusion_comp_gridBottomRectangle :
    leftSquareInclusion ≫ gridBottomRectangle G = prismBottomSquare (gridLeftPrism G) :=
  leftSquareInclusion_comp_whiskerLeft G 0

theorem leftSquareInclusion_comp_gridOuterRectangle :
    leftSquareInclusion ≫ gridOuterRectangle G = prismOuterSquare (gridLeftPrism G) :=
  leftSquareInclusion_comp_whiskerLeft G 1

end Grid

/-- The grid input to HTT Proposition 7.3.1.6(4) for geometric morphisms `p_* : X ⟶ Y` and
`q_* : Y ⟶ Z`: every Cartesian rectangle `R` with right edge `q_* ∘ p_*` is the outer rectangle of
a grid `G : Δ[2] ⊗ Δ[2] ⟶ rTop.{u}` whose upper rectangle is Cartesian with right edge `p_*` and
whose lower rectangle is Cartesian with right edge `q_*`. Such grids are built from pullbacks in
the ∞-category of ∞-topoi (HTT Proposition 6.3.4.6). -/
@[expose] def HasCompositionGrids {X Y Z : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) (q : GeometricMorphism.{u, u + 1} Y Z) : Prop :=
  ∀ R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
    IsCartesianRectangle R → rectangleRightEdge R = geometricMorphismEdge (p.comp q) →
    ∃ G : (Δ[2] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u},
      gridOuterRectangle G = R ∧
      IsCartesianRectangle (gridTopRectangle G) ∧
      rectangleRightEdge (gridTopRectangle G) = geometricMorphismEdge p ∧
      IsCartesianRectangle (gridBottomRectangle G) ∧
      rectangleRightEdge (gridBottomRectangle G) = geometricMorphismEdge q

/-- **HTT Proposition 7.3.1.6(4)**, assuming the grid input `HasCompositionGrids p q` and the prism
coherence `ToposPrismCoherence`: if `p_* : X ⟶ Y` and `q_* : Y ⟶ Z` are proper geometric
morphisms, then so is `q_* ∘ p_*`. -/
theorem isProperGeometricMorphism_comp {X Y Z : SSet.{u + 1}}
    {p : GeometricMorphism.{u, u + 1} X Y} {q : GeometricMorphism.{u, u + 1} Y Z}
    (hp : IsProperGeometricMorphism p) (hq : IsProperGeometricMorphism q)
    (hGrid : HasCompositionGrids p q) (hCoh : ToposPrismCoherence.{u}) :
    IsProperGeometricMorphism (p.comp q) := by
  intro R hR hEdge
  obtain ⟨G, rfl, hTop, hTopEdge, hBottom, hBottomEdge⟩ := hGrid R hR hEdge
  have h₁ := hp _ hTop hTopEdge
  have h₂ := hq _ hBottom hBottomEdge
  rw [leftSquareInclusion_comp_gridTopRectangle] at h₁
  rw [leftSquareInclusion_comp_gridBottomRectangle] at h₂
  rw [leftSquareInclusion_comp_gridOuterRectangle]
  exact isLeftAdjointableToposSquare_prismOuterSquare _ (hCoh _) h₁ h₂

end

end ProperGeometricMorphisms

end HigherToposTheory
