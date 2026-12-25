module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.FundamentalGroupoidComparison
public import HigherToposTheory.Chapter1.SimplicialNerve
public import HigherToposTheory.Chapter2.CoherentNerveEdge
public import HigherToposTheory.Chapter4.RetractInnerAnodyne
public import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
public import HigherToposTheory.Chapter4.InfinityColimitComparison
public import HigherToposTheory.Chapter4.NatSpineCofinality
public import HigherToposTheory.Chapter5.CoherentNerveBoundaryFillers
import all HigherToposTheory.Chapter5.CoherentNerveBoundaryFillers
import all HigherToposTheory.Chapter1.CoherentBoundaryImage
import all HigherToposTheory.Chapter1.CoherentBoundaryPaths
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting
import HigherToposTheory.Chapter1.EdgeHomotopyCategoryComparison
import all HigherToposTheory.Chapter4.RetractInnerAnodyne
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundaryVertex
import HigherToposTheory.Chapter5.Presheaves
import HigherToposTheory.Chapter5.PresheafSequentialColimits
public import HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEndpoint
import HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import all HigherToposTheory.Chapter5.RealizedCoherentBoundary
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
public import HigherToposTheory.Chapter2.LeftAnodynePrism
import LeanFormalizations.Quasicategories.CoherentRelativeRetraction
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

/-!
# Coherent idempotents from the mapping-space triangle

HTT Proposition 4.4.5.20 (April 2017, printed pp. 310–313) in the
coherent realization model of the endomorphism mapping space. The long Hom of
the actual 3-simplex contains the square whose sides come from its four
triangular faces, with the two upper sides
given by composition with the original edge. The endpoint-path calculation
generalizes the one in `Chapter4.IntervalIdempotentObstruction`.

For the converse, the endpoint of the realized boundary of a tetrahedron is
the boundary of a square. Its lower sides come from the two faces containing
the long edge. Its upper sides are the whiskerings of the other two faces.
Filling the prescribed tetrahedral boundary is equivalent to commutativity
of this square in the fundamental groupoid of its endpoint mapping space.
The square uses the two triangles from the pinned
`LeanFormalizations.Quasicategories.SimplicialSquareGluing` construction.

A prescribed mapping-space class gives an actual triangle in the coherent nerve.
Boundary-relative descent along the realization unit supplies a source triangle
with all three edges fixed and a prism from its image to the chosen representative.
The prism supplies three tetrahedra whose side faces are degeneracies of the
prescribed edges. Identity whiskering and the constant sides of their squares
identify the source triangle's class with the chosen class in the original
endpoint Hom.

The source proof uses its tetrahedron criterion for the four faces `σ'`, `σₙ`, `τₙ`,
and `τₙ₊₁` in faces 3, 2, 1, and 0. The two-cone argument continues on
printed p. 313 (PDF p. 331). The printed Yoneda embedding supplies the
presheaf enlargement for an arbitrary original quasicategory.
-/

@[expose] public section

open CategoryTheory Opposite SSet MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.EnrichedCategory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Boundary, spine, and retraction constructions -/

section IntervalChart

open CategoryTheory.Limits

open scoped Classical in
private def intervalCoordinates : ULift.{u} (Fin 2) ≃o Set (ULift.{u} (Fin 1)) where
  toFun i := if i.down = 0 then ∅ else Set.univ
  invFun a := if ULift.up (0 : Fin 1) ∈ a then ULift.up 1 else ULift.up 0
  left_inv := by
    rintro ⟨i⟩
    fin_cases i <;> simp
  right_inv := by
    intro a
    ext j
    obtain rfl : j = ULift.up (0 : Fin 1) := Subsingleton.elim ..
    by_cases h : ULift.up (0 : Fin 1) ∈ a <;> simp [h]
  map_rel_iff' := by
    rintro ⟨i⟩ ⟨j⟩
    fin_cases i <;> fin_cases j <;> simp

/-- The one-dimensional Boolean cube is the ordered simplicial interval. -/
@[no_expose] def simplicialIntervalCubeIso : (Δ[1] : SSet.{u}) ≅ simplicialCube 1 :=
  stdSimplex.isoNerve 1 ≪≫ nerveFunctor.mapIso
    (Cat.isoOfEquiv (C := Cat.of (ULift.{u} (Fin 2)))
      (D := Cat.of (Set (ULift.{u} (Fin 1)))) (show (ULift.{u} (Fin 2)) ≌ (Set (ULift.{u} (Fin 1))) from
        OrderIso.equivalence intervalCoordinates)
      intervalCoordinates.left_inv intervalCoordinates.right_inv)

private theorem simplicialIntervalCubeIso_app_mem {n : ℕ} (x : (Δ[1] : SSet.{u}) _⦋n⦌)
    (j : Fin (n + 1)) :
    ULift.up (0 : Fin 1) ∈ (simplicialIntervalCubeIso.hom.app _ x).obj j ↔ x j ≠ 0 := by
  change ULift.up (0 : Fin 1) ∈ intervalCoordinates (ULift.up (x j)) ↔ x j ≠ 0
  by_cases h : x j = 0 <;> simp [intervalCoordinates, h]

private theorem intervalCube_boundary_preimage :
    (boundary 1 : (Δ[1] : SSet.{u}).Subcomplex) =
      (simplicialCubeBoundary 1).preimage simplicialIntervalCubeIso.hom := by
  ext ⟨⟨n⟩⟩ x
  rw [Subcomplex.preimage_obj, Set.mem_preimage, simplicialCubeBoundary, Subfunctor.max_obj,
    Set.mem_union, Subfunctor.iSup_obj, Subfunctor.iSup_obj, Set.mem_iUnion, Set.mem_iUnion,
    mem_boundary_iff_notMem_range]
  simp only [(Subsingleton.elim · (0 : Fin 1)), exists_const]
  change (∃ k : Fin 2, k ∉ Set.range x) ↔
    (ULift.up (0 : Fin 1) ∈ (simplicialIntervalCubeIso.hom.app _ x).obj 0 ∨
      ULift.up (0 : Fin 1) ∉ (simplicialIntervalCubeIso.hom.app _ x).obj (Fin.last n))
  rw [simplicialIntervalCubeIso_app_mem, simplicialIntervalCubeIso_app_mem, not_ne_iff]
  have hmono : Monotone x := (SSet.stdSimplex.asOrderHom x).monotone
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inl fun h ↦ hk ⟨0, h⟩
    · refine Or.inr ?_
      have h : x (Fin.last n) ≠ 1 := fun h ↦ hk ⟨Fin.last n, h⟩
      revert h
      generalize x (Fin.last n) = j
      fin_cases j <;> simp
  · rintro (h | h)
    · exact ⟨0, fun ⟨j, hj⟩ ↦ h (le_antisymm (hj ▸ hmono (Fin.zero_le j)) (Fin.zero_le _))⟩
    · refine ⟨1, ?_⟩
      rintro ⟨j, hj⟩
      have hj' := hmono (Fin.le_last j)
      rw [hj, h] at hj'
      exact (by decide : ¬(1 : Fin 2) ≤ 0) hj'

/-- The same interval chart restricted to the two actual boundary vertices. -/
@[no_expose] def simplicialIntervalCubeBoundaryIso : (∂Δ[1] : SSet.{u}) ≅ (simplicialCubeBoundary 1 : SSet.{u}) :=
  SSet.Subcomplex.eqToIso intervalCube_boundary_preimage ≪≫
    subcomplexPreimageIso simplicialIntervalCubeIso _

/-- The interval and boundary charts commute with the boundary inclusions. -/
@[reassoc]
theorem simplicialIntervalCubeBoundaryIso_ι :
    simplicialIntervalCubeBoundaryIso.hom ≫ (simplicialCubeBoundary 1).ι =
      (boundary 1).ι ≫ simplicialIntervalCubeIso.hom := by
  rw [simplicialIntervalCubeBoundaryIso, Iso.trans_hom, Category.assoc]
  change _ ≫ subcomplexComparison simplicialIntervalCubeIso.hom le_rfl ≫ _ = _
  rw [subcomplexComparison_ι, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Every morphism of the fundamental groupoid of a Kan complex has a single
edge representative with the specified source and target. -/
theorem fundamentalGroupoid_homMk_surjective {M : SSet.{u}} [M.KanComplex]
    {a b : M _⦋0⦌} : Function.Surjective
      (SSet.FundamentalGroupoid.homMk : Edge a b → _) := by
  intro h
  let F := (Cat.equivOfIso (homotopyCategoryIsoFundamentalGroupoid M)).inverse
  let G := (Cat.equivOfIso (homotopyCategoryIsoEdgeHomotopyCategory M)).functor
  obtain ⟨e, he⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective (G.map (F.map h))
  refine ⟨Edge.ofTruncated e, (F ⋙ G).map_injective ?_⟩
  change G.map ((fromFundamentalGroupoid M).map
    (SSet.FundamentalGroupoid.homMk (Edge.ofTruncated e))) = _
  rw [fromFundamentalGroupoid_map_homMk]
  change (homotopyCategoryIsoEdgeHomotopyCategory M).hom.toFunctor.map _ = _
  rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map]
  exact he

end IntervalChart

section SpineConstructions

open CategoryTheory.Limits MorphismProperty

private def natSpineIntervalSimplex {d : SimplexCategoryᵒᵖ}
    (x : (natSpine.{u} : SSet.{u}).obj d) : (Δ[1] : SSet.{u}).obj d :=
  stdSimplex.objMk
    { toFun := fun i ↦ if (x.val.obj i).down ≤ (x.val.obj 0).down then 0 else 1
      monotone' := by
        intro i j hij
        have h := ULift.down_le.2 (x.val.monotone hij)
        dsimp only
        split <;> split <;> (try decide)
        omega }

set_option backward.isDefEq.respectTransparency false in
/-- A sequence of edges with matching endpoints defines a diagram on the
literal countable spine. Each simplex is evaluated in the edge indexed by
its first vertex. -/
@[no_expose] def natSpineDiagram {C : SSet.{u}} (e : ℕ → ((Δ[1] : SSet.{u}) ⟶ C))
    (he : ∀ n, stdSimplex.δ (0 : Fin 2) ≫ e n = stdSimplex.δ (1 : Fin 2) ≫ e (n + 1)) :
    (natSpine.{u} : SSet.{u}) ⟶ C where
  app d := ↾fun x ↦ (e (x.val.obj 0).down).app d (natSpineIntervalSimplex x)
  naturality d d' f := by
    apply ConcreteCategory.hom_ext
    intro x
    let y := (natSpine.{u} : SSet.{u}).map f x
    let x₀ := (x.val.obj 0).down
    let y₀ := (y.val.obj 0).down
    let g := f.unop.toOrderHom
    change (e y₀).app d' (natSpineIntervalSimplex y) =
      C.map f ((e x₀).app d (natSpineIntervalSimplex x))
    rw [← NatTrans.naturality_apply (e x₀)]
    have map_obj (i : Fin (d'.unop.len + 1)) : (y.val.obj i).down = (x.val.obj (g i)).down := rfl
    have hxy : x₀ ≤ y₀ := ULift.down_le.2 (x.val.monotone (Fin.zero_le (g 0)))
    have hbound (i : Fin (d.unop.len + 1)) : (x.val.obj i).down ≤ x₀ + 1 :=
      (ULift.down_le.2 (x.val.monotone (Fin.le_last i))).trans x.property
    by_cases h : x₀ = y₀
    · rw [← h]
      apply congrArg ((e x₀).app d')
      apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext i
      change (if (y.val.obj i).down ≤ y₀ then (0 : Fin 2) else 1) =
        if (x.val.obj (g i)).down ≤ x₀ then 0 else 1
      rw [map_obj, h]
    · have hsucc : y₀ = x₀ + 1 := by
        have hi := hbound (g 0)
        change (x.val.obj (g 0)).down ≤ x₀ + 1 at hi
        rw [← map_obj] at hi
        omega
      have hy : natSpineIntervalSimplex y = stdSimplex.const 1 0 d' := by
        apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext i
        change (if (y.val.obj i).down ≤ y₀ then (0 : Fin 2) else 1) = 0
        have hi := hbound (g i)
        rw [map_obj i]
        exact ite_eq_left (by omega)
      have hx : (Δ[1] : SSet.{u}).map f (natSpineIntervalSimplex x) = stdSimplex.const 1 1 d' := by
        apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext i
        change (if (x.val.obj (g i)).down ≤ x₀ then (0 : Fin 2) else 1) = 1
        have hm : y₀ ≤ (x.val.obj (g i)).down :=
          ULift.down_le.2 (x.val.monotone (g.monotone (Fin.zero_le i)))
        exact ite_eq_right (by omega)
      rw [hy, hx, hsucc]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (he x₀) d')
        (stdSimplex.const 0 0 d')).symm

/-- The literal edge from vertex `n` to vertex `n + 1` of the countable spine. -/
def natSpineSucc (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ (natSpine.{u} : SSet.{u}) :=
  SSet.yonedaEquiv.symm ⟨natSuccEdge n, (mem_natSpine_iff _).2 (le_refl (n + 1))⟩

/-- The target of the `n`th spine edge is the source of the next edge. -/
theorem natSpineSucc_target_source (n : ℕ) :
    stdSimplex.δ (0 : Fin 2) ≫ natSpineSucc.{u} n =
      stdSimplex.δ (1 : Fin 2) ≫ natSpineSucc (n + 1) := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
  unfold natSpineSucc
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact Subtype.ext (ComposableArrows.ext₀ rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The successive edges determine a map out of the literal countable spine. -/
theorem natSpine_hom_ext {C : SSet.{u}} {f g : (natSpine.{u} : SSet.{u}) ⟶ C}
    (h : ∀ n, natSpineSucc n ≫ f = natSpineSucc n ≫ g) : f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  let z : (nerve (ULift.{u} ℕ)).obj d := x.val
  have hx : z ∈ natSpine.{u}.obj d := x.property
  rw [natSpine_eq_iSup_ofSimplex, Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  obtain ⟨n, hn⟩ := hx
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv (natSuccEdge n), ← Subcomplex.range_eq_ofSimplex] at hn
  obtain ⟨a, ha⟩ := hn
  have ha' : (natSpineSucc n).app d a = x := by
    apply Subtype.ext
    have hι : natSpineSucc n ≫ natSpine.{u}.ι = SSet.yonedaEquiv.symm (natSuccEdge n) :=
      SSet.yonedaEquiv_symm_comp _ _
    change (natSpineSucc n ≫ natSpine.{u}.ι).app d a = z
    rwa [hι]
  have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app (h n) d) a
  change f.app d ((natSpineSucc n).app d a) = g.app d ((natSpineSucc n).app d a) at hcomp
  rwa [ha'] at hcomp

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem natSpineSucc_diagram {C : SSet.{u}} (e : ℕ → ((Δ[1] : SSet.{u}) ⟶ C)) (he) (n : ℕ) :
    natSpineSucc n ≫ natSpineDiagram e he = e n := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, natSpineSucc, Equiv.apply_symm_apply]
  change (e n).app (op ⦋1⦌) (natSpineIntervalSimplex ⟨natSuccEdge n, _⟩) = SSet.yonedaEquiv (e n)
  rw [show natSpineIntervalSimplex ⟨natSuccEdge n, (mem_natSpine_iff _).2 (le_refl (n + 1))⟩ =
      SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) from by
    apply stdSimplex.ext
    intro i
    fin_cases i
    · exact ite_eq_left (le_refl _)
    · exact ite_eq_right (Nat.not_succ_le_self n)]
  exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (Category.id_comp (e n)))

/-- Assemble diagrams on the joined countable spine from their successive
joined edges. The right factor is fixed throughout. For a point, the input
is the sequence of triangles in a cone. For an edge, it is the sequence of
tetrahedra in the comparison of two cones. -/
theorem exists_natSpine_join_of_cells {V C : SSet.{u}} (v : V ⟶ C)
    (s : ℕ → (simplicialJoin (Δ[1] : SSet.{u}) V ⟶ C))
    (hv : ∀ n, simplicialJoinInr _ V ≫ s n = v)
    (hs : ∀ n,
      simplicialJoinBifunctor.map (Prod.mkHom (stdSimplex.δ (0 : Fin 2)) (𝟙 V)) ≫ s n =
      simplicialJoinBifunctor.map (Prod.mkHom (stdSimplex.δ (1 : Fin 2)) (𝟙 V)) ≫ s (n + 1)) :
    ∃ f : simplicialJoin (natSpine.{u} : SSet.{u}) V ⟶ C,
      simplicialJoinInr _ V ≫ f = v ∧
      ∀ n, simplicialJoinBifunctor.map (Prod.mkHom (natSpineSucc n) (𝟙 V)) ≫ f = s n := by
  let e (n : ℕ) := (simplicialOvercategoryHomEquiv v (Δ[1] : SSet.{u})).symm ⟨s n, hv n⟩
  have heval (n : ℕ) : (simplicialOvercategoryHomEquiv v _ (e n)).val = s n :=
    congrArg Subtype.val ((simplicialOvercategoryHomEquiv v _).apply_symm_apply ⟨s n, hv n⟩)
  have he (n : ℕ) : stdSimplex.δ (0 : Fin 2) ≫ e n = stdSimplex.δ (1 : Fin 2) ≫ e (n + 1) := by
    apply (simplicialOvercategoryHomEquiv v _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, simplicialOvercategoryHomEquiv_naturality,
      heval, heval]
    exact hs n
  let E := simplicialOvercategoryHomEquiv v (natSpine.{u} : SSet.{u})
  refine ⟨(E (natSpineDiagram e he)).val, (E (natSpineDiagram e he)).property, fun n ↦ ?_⟩
  change _ ≫ (simplicialOvercategoryHomEquiv v _ (natSpineDiagram e he)).val = _
  rw [← simplicialOvercategoryHomEquiv_naturality, natSpineSucc_diagram, heval]

/-- The cone of HTT Proposition 4.4.5.20 (printed p. 311) obtained by
repeating one triangle whose three prescribed edges are the same loop. -/
theorem exists_natSpine_repeated_triangle_cone {C : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ C) (t : (Δ[2] : SSet.{u}) ⟶ C)
    (he : stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ (1 : Fin 2) ≫ e)
    (ht : ∀ i : Fin 3, stdSimplex.δ i ≫ t = e) :
    ∃ c : simplicialJoin (natSpine.{u} : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl _ _ ≫ c = natSpineDiagram (fun _ ↦ e) (fun _ ↦ he) ∧
      ∀ n, simplicialJoinBifunctor.map
        (Prod.mkHom (natSpineSucc n) (𝟙 (Δ[0] : SSet.{u}))) ≫ c =
        (simplicialJoinStdIso 1 0).hom ≫ t := by
  let s := (simplicialJoinStdIso.{u} 1 0).hom ≫ t
  let v := simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0] ≫ s
  have face (i : Fin 2) : simplicialJoinBifunctor.map
      (Prod.mkHom (stdSimplex.δ i) (𝟙 (Δ[0] : SSet.{u}))) ≫ s =
      (simplicialJoinStdIso 0 0).hom ≫ e := by
    have h : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
        SimplexCategory.δ i.castSucc := by
      fin_cases i <;> decide
    have hjoin : simplicialJoinBifunctor.map
        (Prod.mkHom (stdSimplex.δ i) (𝟙 (Δ[0] : SSet.{u}))) ≫ (simplicialJoinStdIso 1 0).hom =
        (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.castSucc := by
      have hnat := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
      have hi : stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u}) :=
        CategoryTheory.Functor.map_id stdSimplex ⦋0⦌
      rw [hi, h] at hnat
      exact hnat
    dsimp only [s]
    rw [← Category.assoc, hjoin, Category.assoc, ht]
  obtain ⟨c, _, hc⟩ := exists_natSpine_join_of_cells v (fun _ ↦ s) (fun _ ↦ rfl)
    (fun _ ↦ (face 0).trans (face 1).symm)
  refine ⟨c, natSpine_hom_ext (fun n ↦ ?_), hc⟩
  rw [natSpineSucc_diagram, ← Category.assoc, ← simplicialJoinInl_naturality, Category.assoc, hc n]
  change simplicialJoinInl _ _ ≫ (simplicialJoinStdIso 1 0).hom ≫ t = e
  rw [← Category.assoc, simplicialJoinStdIso_inl]
  rw [show AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) from by decide]
  exact ht 2

/-- Restrictions to the right factor and to the joined spine edges determine
the whole joined diagram. -/
theorem natSpine_join_hom_ext {V C : SSet.{u}}
    {f g : simplicialJoin (natSpine.{u} : SSet.{u}) V ⟶ C}
    (hv : simplicialJoinInr _ V ≫ f = simplicialJoinInr _ V ≫ g)
    (h : ∀ n, simplicialJoinBifunctor.map (Prod.mkHom (natSpineSucc n) (𝟙 V)) ≫ f =
      simplicialJoinBifunctor.map (Prod.mkHom (natSpineSucc n) (𝟙 V)) ≫ g) : f = g := by
  let v := simplicialJoinInr _ V ≫ g
  let E := simplicialOvercategoryHomEquiv v (natSpine.{u} : SSet.{u})
  let a := E.symm ⟨f, hv⟩
  let b := E.symm ⟨g, rfl⟩
  have ha : (E a).val = f := congrArg Subtype.val (E.apply_symm_apply ⟨f, hv⟩)
  have hb : (E b).val = g := congrArg Subtype.val (E.apply_symm_apply ⟨g, rfl⟩)
  have hab : a = b := by
    apply natSpine_hom_ext
    intro n
    apply (simplicialOvercategoryHomEquiv v _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, simplicialOvercategoryHomEquiv_naturality]
    exact (congrArg (_ ≫ ·) ha).trans ((h n).trans (congrArg (_ ≫ ·) hb).symm)
  exact ha.symm.trans ((congrArg (fun q ↦ (E q).val) hab).trans hb)

/-- Glue the tetrahedra for the comparison of two cones in HTT Proposition
4.4.5.20, printed p. 312. The comparison has the two whole cones and its
prescribed apex edge as its restrictions. -/
theorem exists_natSpine_comparison_of_cells {C : SSet.{u}}
    (c : Fin 2 → (simplicialJoin (natSpine.{u} : SSet.{u}) Δ[0] ⟶ C))
    (v : (Δ[1] : SSet.{u}) ⟶ C)
    (s : ℕ → (simplicialJoin (Δ[1] : SSet.{u}) Δ[1] ⟶ C))
    (hv : ∀ n, simplicialJoinInr _ _ ≫ s n = v)
    (hc : ∀ i, simplicialJoinInr _ _ ≫ c i = stdSimplex.δ i ≫ v)
    (hs : ∀ n,
      simplicialJoinBifunctor.map (Prod.mkHom (stdSimplex.δ (0 : Fin 2)) (𝟙 (Δ[1] : SSet.{u}))) ≫ s n =
      simplicialJoinBifunctor.map (Prod.mkHom (stdSimplex.δ (1 : Fin 2)) (𝟙 (Δ[1] : SSet.{u}))) ≫ s (n + 1))
    (hface : ∀ n i, simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.δ i)) ≫ s n =
      simplicialJoinBifunctor.map (Prod.mkHom (natSpineSucc n) (𝟙 (Δ[0] : SSet.{u}))) ≫ c i) :
    ∃ f : simplicialJoin (natSpine.{u} : SSet.{u}) Δ[1] ⟶ C,
      simplicialJoinInr _ _ ≫ f = v ∧
      ∀ i, simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (natSpine.{u} : SSet.{u})) (stdSimplex.δ i)) ≫ f =
        c i := by
  obtain ⟨f, hf, hcell⟩ := exists_natSpine_join_of_cells v s hv hs
  refine ⟨f, hf, fun i ↦ natSpine_join_hom_ext ?_ (fun n ↦ ?_)⟩
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hf, hc]
  · let a := natSpineSucc.{u} n
    let b := stdSimplex.δ.{u} i
    have exchange :
        simplicialJoinBifunctor.map (Prod.mkHom a (𝟙 (Δ[0] : SSet.{u}))) ≫
          simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (natSpine.{u} : SSet.{u})) b) =
        simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (Δ[1] : SSet.{u})) b) ≫
          simplicialJoinBifunctor.map (Prod.mkHom a (𝟙 (Δ[1] : SSet.{u}))) := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      congr 1
    rw [← Category.assoc, exchange, Category.assoc, hcell, hface]

/-- Sequential colimits give colimit cones on the literal countable spine.
The inner-anodyne inclusion extends the prescribed diagram to `N(ℕ)` and
cofinal restriction of its colimit cone retains the original spine diagram. -/
theorem exists_colimitDiagram_natSpine_of_sequential_colimits
    {C : SSet.{u}} [C.Quasicategory]
    (hseq : ∀ p : nerve (ULift.{u} ℕ) ⟶ C,
      ∃ c : simplicialJoin (nerve (ULift.{u} ℕ)) (Δ[0] : SSet.{u}) ⟶ C,
        simplicialJoinInl _ _ ≫ c = p ∧ IsColimitDiagram c)
    (f : (natSpine.{u} : SSet.{u}) ⟶ C) :
    ∃ c : simplicialJoin (natSpine.{u} : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl _ _ ≫ c = f ∧ IsColimitDiagram c := by
  let q := terminal.from C
  have hq : innerFibrations q :=
    (innerFibration_iff _).1 ((quasicategory_iff_innerFibration C).1 inferInstance)
  have sq : CommSq f natSpine.{u}.ι q (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((innerAnodyneExtensions_natSpine_ι q hq).sq_hasLift sq).exists_lift
  obtain ⟨c, hc, hcolim⟩ := hseq l.l
  refine ⟨simplicialJoinBifunctor.map (Prod.mkHom natSpine.{u}.ι (𝟙 (Δ[0] : SSet.{u}))) ≫ c, ?_,
    (isColimitDiagram_restrict_iff isCofinal_natSpine_ι c).1 hcolim⟩
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hc, l.fac_left]

end SpineConstructions

section PrescribedRetraction

open CategoryTheory.Limits MonoidalClosed MorphismProperty WalkingRetract

/-! ### Retraction with a prescribed composite edge -/

-- Attach the opposite triangle along its two short edges. In the
-- resulting subcomplex both composition triangles are retained.
private def compositeSimplex : (Δ[2] : SSet.{u}) ⟶ IdemPlus.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₂ WalkingRetract.r WalkingRetract.i)

private abbrev RetWithComposite : IdemPlus.{u}.Subcomplex :=
  Ret.{u} ⊔ Subcomplex.range compositeSimplex

set_option backward.isDefEq.respectTransparency false in
private theorem compositeSimplex_short_face (j : Fin 3) (hj : j ≠ 1) :
    stdSimplex.δ.{u} j ≫ compositeSimplex =
      stdSimplex.δ j.rev ≫ retractSimplex := by
  unfold compositeSimplex retractSimplex
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
  fin_cases j
  · apply congrArg (fun s : IdemPlus.{u} _⦋1⦌ ↦ SSet.yonedaEquiv.symm s)
    exact (nerve.δ₀_mk₂_eq WalkingRetract.r WalkingRetract.i).trans (nerve.δ₂_mk₂_eq WalkingRetract.i WalkingRetract.r).symm
  · exact False.elim (hj rfl)
  · apply congrArg (fun s : IdemPlus.{u} _⦋1⦌ ↦ SSet.yonedaEquiv.symm s)
    exact (nerve.δ₂_mk₂_eq WalkingRetract.r WalkingRetract.i).trans (nerve.δ₀_mk₂_eq WalkingRetract.i WalkingRetract.r).symm

set_option backward.isDefEq.respectTransparency false in
private theorem compositeHorn_range :
    Subcomplex.range ((horn 2 1).ι ≫ compositeSimplex.{u}) ≤ Ret.{u} := by
  intro q a ha
  obtain ⟨s, rfl⟩ := ha
  have hex : ∃ (j : Fin 3) (_ : j ≠ 1) (f : q.unop ⟶ ⦋1⦌),
      s.val = (stdSimplex.δ j).app q (stdSimplex.objEquiv.symm f) := by
    let v := s.val
    have hs : v ∈ (horn 2 1).obj q := s.property
    rw [horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hs
    obtain ⟨⟨j,hj⟩, hs⟩ := hs
    rw [stdSimplex.face_singleton_compl, Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨f, hf⟩ := hs
    exact ⟨j,hj,f,hf.symm⟩
  obtain ⟨j, hj, f, h⟩ := hex
  change compositeSimplex.app q s.val ∈ _
  rw [h]
  exact ⟨(stdSimplex.δ j.rev).app q (stdSimplex.objEquiv.symm f),
    (congrArg (fun a : (Δ[1] : SSet.{u}) ⟶ IdemPlus.{u} ↦
      a.app q (stdSimplex.objEquiv.symm f)) (compositeSimplex_short_face j hj)).symm⟩

private theorem mk₁_injective {a b : WalkingRetract} {f g : a ⟶ b}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) : f = g := by
  have hh := CategoryTheory.Functor.congr_hom h (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  change f = eqToHom (rfl : a = a) ≫ g ≫ eqToHom (rfl : b = b) at hh
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hh

set_option backward.isDefEq.respectTransparency false in
private theorem idemEdge_notMem_ret : ComposableArrows.mk₁ e.{u} ∉ Ret.{u}.obj (op ⦋1⦌) := by
  rintro ⟨s, hs⟩
  have h (k : Fin 2) : s k = 1 := by
    have ht := congrArg (fun f : IdemPlus.{u} _⦋1⦌ ↦ f.obj k) hs
    rw [retractSimplex_app_obj] at ht
    by_contra hk
    have ht' : retractObj (s k) = WalkingRetract.X := ht.trans (by fin_cases k <;> rfl)
    exact X_ne_Y (ht'.symm.trans ((retractObj_eq_Y_iff _).2 hk))
  have hx : s = (Δ[2] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 1) :=
    stdSimplex.ext _ _ h
  rw [hx] at hs
  change retractSimplex.{u}.app (op ⦋1⦌)
    ((Δ[2] : SSet.{u}).map (SimplexCategory.σ (0 : Fin 1)).op (stdSimplex.obj₀Equiv.symm 1)) =
      ComposableArrows.mk₁ e at hs
  rw [NatTrans.naturality_apply] at hs
  have hX : retractSimplex.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      ComposableArrows.mk₀ WalkingRetract.X := ComposableArrows.ext₀ rfl
  rw [hX] at hs
  have hdeg : (nerve WalkingRetract).σ 0 (ComposableArrows.mk₀ WalkingRetract.X) = ComposableArrows.mk₁ (𝟙 WalkingRetract.X) :=
    nerve.σ₀_mk₀_eq WalkingRetract.X
  exact e_ne_id (mk₁_injective (hdeg.symm.trans hs).symm)

private def edgeFromZero {n : ℕ} (k : Fin (n + 1)) : ⦋1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨![0, k], fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact Fin.zero_le k
    · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) hij)
    · exact le_rfl⟩

private theorem horn_compl_zero {n : ℕ} (s : (Δ[2] : SSet.{u}) _⦋n⦌)
    (hs : s ∉ (horn 2 1).obj (op ⦋n⦌)) : s 0 = 0 := by
  obtain ⟨j, hj⟩ : (0 : Fin 3) ∈ Set.range s := by
    by_contra hc
    exact hs ((mem_horn_iff_notMem_range s 1).2 ⟨0, by decide, hc⟩)
  exact le_antisymm ((stdSimplex.monotone_apply s (Fin.zero_le j)).trans hj.le) (Fin.zero_le _)

private abbrev compositeEdgeFromZero (k : Fin 3) : IdemPlus.{u} _⦋1⦌ :=
  compositeSimplex.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (edgeFromZero k))

private theorem compositeEdgeFromZero_zero :
    compositeEdgeFromZero.{u} 0 = ComposableArrows.mk₁ (𝟙 (WalkingRetract.X : WalkingRetract)) :=
  ComposableArrows.ext₁ rfl rfl rfl

private theorem compositeEdgeFromZero_two :
    compositeEdgeFromZero.{u} 2 = ComposableArrows.mk₁ e.{u} :=
  ComposableArrows.ext₁ rfl rfl rfl

private theorem compositeEdgeFromZero_injective : Function.Injective compositeEdgeFromZero.{u} := by
  intro a b h
  have ht := congrArg (fun z : IdemPlus.{u} _⦋1⦌ ↦ z.obj 1) h
  fin_cases a <;> fin_cases b
  all_goals try rfl
  · exact (X_ne_Y ht).elim
  · have hh := compositeEdgeFromZero_zero.symm.trans (h.trans compositeEdgeFromZero_two)
    exact (e_ne_id ((mk₁_injective hh).symm)).elim
  · exact (X_ne_Y ht.symm).elim
  · exact (X_ne_Y ht.symm).elim
  · have hh := compositeEdgeFromZero_two.symm.trans (h.trans compositeEdgeFromZero_zero)
    exact (e_ne_id (mk₁_injective hh)).elim
  · exact (X_ne_Y ht).elim

set_option backward.isDefEq.respectTransparency false in
private theorem compositeSimplex_restrict {n : ℕ} (s : (Δ[2] : SSet.{u}) _⦋n⦌) (hs : s 0 = 0)
    (k : Fin (n + 1)) :
    IdemPlus.{u}.map (edgeFromZero k).op (compositeSimplex.app (op ⦋n⦌) s) =
      compositeEdgeFromZero (s k) := by
  rw [← NatTrans.naturality_apply]
  apply congrArg (compositeSimplex.app (op ⦋1⦌))
  apply stdSimplex.ext
  intro j
  fin_cases j
  · exact hs
  · rfl

private theorem compositeSimplex_injective_off_horn {n : ℕ} (s t : (Δ[2] : SSet.{u}) _⦋n⦌)
    (hs : s ∉ (horn 2 1).obj (op ⦋n⦌)) (ht : t ∉ (horn 2 1).obj (op ⦋n⦌))
    (h : compositeSimplex.app (op ⦋n⦌) s = compositeSimplex.app (op ⦋n⦌) t) : s = t := by
  apply stdSimplex.ext
  intro k
  apply compositeEdgeFromZero_injective
  rw [← compositeSimplex_restrict s (horn_compl_zero s hs) k,
    ← compositeSimplex_restrict t (horn_compl_zero t ht) k, h]

private theorem compositeSimplex_preimage_Ret {n : ℕ} (s : (Δ[2] : SSet.{u}) _⦋n⦌) :
    compositeSimplex.app (op ⦋n⦌) s ∈ Ret.{u}.obj (op ⦋n⦌) ↔ s ∈ (horn 2 1).obj (op ⦋n⦌) := by
  constructor
  · intro h
    by_contra hs
    obtain ⟨k, hk⟩ : (2 : Fin 3) ∈ Set.range s := by
      by_contra hc
      exact hs ((mem_horn_iff_notMem_range s 1).2 ⟨2, by decide, hc⟩)
    have hh := Ret.{u}.map (edgeFromZero k).op h
    change IdemPlus.{u}.map (edgeFromZero k).op (compositeSimplex.app (op ⦋n⦌) s) ∈ Ret.{u}.obj (op ⦋1⦌) at hh
    rw [compositeSimplex_restrict s (horn_compl_zero s hs) k, hk, compositeEdgeFromZero_two] at hh
    exact idemEdge_notMem_ret hh
  · intro hs
    exact compositeHorn_range _ ⟨⟨s, hs⟩, rfl⟩

private def hornToRet : (Λ[2, 1] : SSet.{u}) ⟶ Ret.{u} :=
  Subcomplex.lift _ compositeHorn_range

private def compositeToUnion : (Δ[2] : SSet.{u}) ⟶ RetWithComposite.{u} :=
  Subcomplex.lift compositeSimplex le_sup_right

private abbrev retToUnion : (Ret.{u} : SSet.{u}) ⟶ RetWithComposite.{u} :=
  Subcomplex.homOfLE le_sup_left

set_option backward.isDefEq.respectTransparency false in
private theorem ret_composite_pushout :
    IsPushout hornToRet.{u} (horn 2 1).ι retToUnion compositeToUnion where
  w := by
    apply (cancel_mono RetWithComposite.{u}.ι).1
    rw [Category.assoc, Subcomplex.homOfLE_ι]
    unfold hornToRet compositeToUnion
    rw [Subcomplex.lift_ι, Category.assoc, Subcomplex.lift_ι]
  isColimit' := ⟨evaluationJointlyReflectsColimits _ (fun ⟨⟨n⟩⟩ ↦ by
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
    have hp : IsPullback (hornToRet.{u}.app (op ⦋n⦌)) ((horn 2 1).ι.app (op ⦋n⦌))
        (retToUnion.app (op ⦋n⦌)) (compositeToUnion.app (op ⦋n⦌)) := by
      rw [Types.isPullback_iff]
      refine ⟨rfl, ?_, ?_⟩
      · intro a b hab
        exact Subtype.ext (congrArg id hab.2)
      · intro a s h
        have hv : a.val = compositeSimplex.app (op ⦋n⦌) s := congrArg Subtype.val h
        have hm : s ∈ (horn 2 1).obj (op ⦋n⦌) :=
          (compositeSimplex_preimage_Ret s).1 (hv ▸ a.property)
        exact ⟨⟨s, hm⟩, Subtype.ext hv.symm, rfl⟩
    have hR : Set.range (retToUnion.{u}.app (op ⦋n⦌)) ⊔
        Set.range (compositeToUnion.app (op ⦋n⦌)) = Set.univ := by
      ext a
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      rcases a.property with h | ⟨s, hs⟩
      · exact Or.inl ⟨⟨a.val, h⟩, Subtype.ext rfl⟩
      · exact Or.inr ⟨s, Subtype.ext hs⟩
    have h (s : (Δ[2] : SSet.{u}) _⦋n⦌) :
        s ∉ Set.range (((horn 2 1).ι : (Λ[2,1] : SSet.{u}) ⟶ Δ[2]).app (op ⦋n⦌)) →
          s ∉ (horn 2 1).obj (op ⦋n⦌) := fun hm hs ↦ hm ⟨⟨s, hs⟩, rfl⟩
    exact Types.isPushout_of_isPullback_of_mono' hp hR
      (fun s t hs ht he ↦ compositeSimplex_injective_off_horn s t (h s hs) (h t ht)
        (congrArg Subtype.val he)))⟩

private theorem retComposite_categoricalEquivalence :
    categoricalEquivalences RetWithComposite.{u}.ι := by
  have h := innerAnodyneExtensions.of_isPushout ret_composite_pushout
    (innerAnodyneExtensions.horn_ι (i := (1 : Fin 3)) (by decide) (by decide))
  have hRet := innerAnodyneExtensions_ret.{u}.categoricalEquivalence
  apply categoricalEquivalences.of_precomp retToUnion _ h.categoricalEquivalence
  rwa [Subcomplex.homOfLE_ι]

set_option backward.isDefEq.respectTransparency false in
/-- Two literal composition triangles of a retraction give an extension to
`Idem` whose edge is exactly the long edge of the second triangle. -/
theorem exists_idem_extension_of_retraction_triangles {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} {e : Edge x x} {r : Edge x y} {i : Edge y x}
    (A : Edge.CompStruct i r (Edge.id y)) (B : Edge.CompStruct r i e) :
    ∃ F : (Idem : SSet.{u}) ⟶ C,
      SSet.yonedaEquiv.symm (idemChainE 1) ≫ F = SSet.yonedaEquiv.symm e.edge := by
  let w : WeakRetractionSimplex C := ⟨A.simplex, y, A.d₁⟩
  let a := (weakRetractionDiagramEquiv C).symm w
  let b := SSet.yonedaEquiv.symm B.simplex
  have ha : retractSimplexToRet ≫ a = SSet.yonedaEquiv.symm A.simplex := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← weakRetractionDiagramEquiv_simplex, Equiv.apply_symm_apply]
  have hagree : hornToRet ≫ a = (horn 2 1).ι ≫ b := by
    apply horn.hom_ext
    intro j hj
    have hk : horn.ι 1 j hj ≫ hornToRet.{u} = stdSimplex.δ j.rev ≫ retractSimplexToRet := by
      apply (cancel_mono Ret.{u}.ι).1
      rw [Category.assoc, hornToRet, Subcomplex.lift_ι, ← Category.assoc, horn.ι_ι,
        compositeSimplex_short_face j hj, Category.assoc]
      rfl
    have hface : horn.ι 1 j hj ≫ hornToRet ≫ a = horn.ι 1 j hj ≫ (horn 2 1).ι ≫ b := by
      rw [← Category.assoc, ← Category.assoc, hk, horn.ι_ι, Category.assoc, ha,
        stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
      fin_cases j
      · exact congrArg SSet.yonedaEquiv.symm (A.d₂.trans B.d₀.symm)
      · exact False.elim (hj rfl)
      · exact congrArg SSet.yonedaEquiv.symm (A.d₀.trans B.d₂.symm)
    exact congrArg (fun m : (Δ[1] : SSet.{u}) ⟶ C ↦
      m.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) hface
  let ab := ret_composite_pushout.desc a b hagree
  obtain ⟨F, hF⟩ := LeanFormalizations.Quasicategories.extends_of_mono_categoricalEquivalence RetWithComposite.{u}.ι
    retComposite_categoricalEquivalence ab
  refine ⟨idemToIdemPlus ≫ F, ?_⟩
  have he : SSet.yonedaEquiv.symm (idemChainE 1) ≫ idemToIdemPlus.{u} =
      stdSimplex.δ (1 : Fin 3) ≫ compositeSimplex := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, compositeSimplex,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    change _ = (nerve WalkingRetract).δ 1 (ComposableArrows.mk₂ WalkingRetract.r WalkingRetract.i)
    rw [nerve.δ₁_mk₂_eq]
    exact ComposableArrows.ext₁ rfl rfl rfl
  rw [← Category.assoc, he, ← Subcomplex.lift_ι (f := compositeSimplex) le_sup_right,
    Category.assoc, Category.assoc, hF]
  change stdSimplex.δ (1 : Fin 3) ≫ compositeToUnion ≫ ab = _
  rw [ret_composite_pushout.inr_desc, stdSimplex.δ_comp_yonedaEquiv_symm, B.d₁]

end PrescribedRetraction

variable {D : Type v} [Category.{u} D] [SimplicialCategory D]

/-- Composition of vertices of enriched mapping spaces, in diagram order. -/
def enrichedCompositionVertex {E : Type v} [EnrichedCategory SSet.{u} E] {x y z : E}
    (a : (x ⟶[SSet.{u}] y) _⦋0⦌) (b : (y ⟶[SSet.{u}] z) _⦋0⦌) :
    (x ⟶[SSet.{u}] z) _⦋0⦌ :=
  (eComp SSet.{u} x y z).app (op ⦋0⦌) (a, b)

/-- Composition of two paths in the enriched mapping spaces. -/
def enrichedCompositionEdge {E : Type v} [EnrichedCategory SSet.{u} E] {x y z : E}
    {a a' : (x ⟶[SSet.{u}] y) _⦋0⦌} {b b' : (y ⟶[SSet.{u}] z) _⦋0⦌}
    (f : Edge a a') (g : Edge b b') :
    Edge (enrichedCompositionVertex a b) (enrichedCompositionVertex a' b') :=
  (Edge.ofTruncated (f.toTruncated.tensor g.toTruncated)).map (eComp SSet.{u} x y z)

/-- The associator identifies the vertices for the two iterated composites. -/
theorem enrichedCompositionVertex_assoc {E : Type v} [EnrichedCategory SSet.{u} E]
    {w x y z : E}
    (a : (w ⟶[SSet.{u}] x) _⦋0⦌) (b : (x ⟶[SSet.{u}] y) _⦋0⦌)
    (c : (y ⟶[SSet.{u}] z) _⦋0⦌) :
    enrichedCompositionVertex (enrichedCompositionVertex a b) c =
      enrichedCompositionVertex a (enrichedCompositionVertex b c) :=
  congrArg (fun f ↦ f.app (op ⦋0⦌) ((a, b), c)) (e_assoc' SSet.{u} w x y z).symm

/-- Composition of two vertices of an enriched endomorphism space, in diagram order. -/
def enrichedEndomorphismComp {x : D} (a b : (x ⟶[SSet.{u}] x) _⦋0⦌) :
    (x ⟶[SSet.{u}] x) _⦋0⦌ :=
  enrichedCompositionVertex a b

/-- The edge obtained by applying enriched composition to a pair of edges. -/
def enrichedEndomorphismEdgeComp {x : D} {a b c d : (x ⟶[SSet.{u}] x) _⦋0⦌}
    (f : Edge a b) (g : Edge c d) :
    Edge (enrichedEndomorphismComp a c) (enrichedEndomorphismComp b d) :=
  enrichedCompositionEdge f g

/-- On vertices, the enriched associator is induced by the associator of the
cartesian product of simplicial sets. -/
theorem enrichedEndomorphismComp_assoc {x : D} (a b c : (x ⟶[SSet.{u}] x) _⦋0⦌) :
    enrichedEndomorphismComp (enrichedEndomorphismComp a b) c =
      enrichedEndomorphismComp a (enrichedEndomorphismComp b c) :=
  enrichedCompositionVertex_assoc a b c

/-- Enriched composition on the fundamental groupoids of Kan mapping spaces. -/
def enrichedGroupoidComp (x y z : D)
    [((x ⟶[SSet.{u}] y) : SSet.{u}).KanComplex]
    [((y ⟶[SSet.{u}] z) : SSet.{u}).KanComplex] :
    FundamentalGroupoid (x ⟶[SSet.{u}] y) × FundamentalGroupoid (y ⟶[SSet.{u}] z) ⥤
      FundamentalGroupoid (x ⟶[SSet.{u}] z) :=
  let A := (x ⟶[SSet.{u}] y)
  let B := (y ⟶[SSet.{u}] z)
  (fromFundamentalGroupoid A).prod (fromFundamentalGroupoid B) ⋙
    SSet.Truncated.HomotopyCategory.BinaryProduct.inverse
      ((SSet.truncation 2).obj A) ((SSet.truncation 2).obj B) ⋙
    SSet.mapHomotopyCategory (eComp SSet.{u} x y z) ⋙ toFundamentalGroupoid _

@[simp] theorem enrichedGroupoidComp_obj (x y z : D)
    [((x ⟶[SSet.{u}] y) : SSet.{u}).KanComplex]
    [((y ⟶[SSet.{u}] z) : SSet.{u}).KanComplex]
    (a : (x ⟶[SSet.{u}] y) _⦋0⦌) (b : (y ⟶[SSet.{u}] z) _⦋0⦌) :
    (enrichedGroupoidComp x y z).obj (SSet.FundamentalGroupoid.mk a, SSet.FundamentalGroupoid.mk b) =
      SSet.FundamentalGroupoid.mk (enrichedCompositionVertex a b) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem enrichedGroupoidComp_map_homMk (x y z : D)
    [((x ⟶[SSet.{u}] y) : SSet.{u}).KanComplex]
    [((y ⟶[SSet.{u}] z) : SSet.{u}).KanComplex]
    {a a' : (x ⟶[SSet.{u}] y) _⦋0⦌} {b b' : (y ⟶[SSet.{u}] z) _⦋0⦌}
    (f : Edge a a') (g : Edge b b') :
    (enrichedGroupoidComp x y z).map
        (Prod.mkHom (SSet.FundamentalGroupoid.homMk f) (SSet.FundamentalGroupoid.homMk g)) =
      SSet.FundamentalGroupoid.homMk (enrichedCompositionEdge f g) := by
  change (toFundamentalGroupoid (x ⟶[SSet.{u}] z)).map
    ((SSet.mapHomotopyCategory (eComp SSet.{u} x y z)).map
      ((SSet.Truncated.HomotopyCategory.BinaryProduct.inverse _ _).map
        (Prod.mkHom ((fromFundamentalGroupoid _).map (SSet.FundamentalGroupoid.homMk f))
          ((fromFundamentalGroupoid _).map (SSet.FundamentalGroupoid.homMk g))))) = _
  rw [fromFundamentalGroupoid_map_homMk, fromFundamentalGroupoid_map_homMk]
  change (toFundamentalGroupoid (x ⟶[SSet.{u}] z)).map
    ((SSet.mapHomotopyCategory (eComp SSet.{u} x y z)).map
      ((SSet.Truncated.HomotopyCategory.BinaryProduct.inverse _ _).map
        (Prod.mkHom (SSet.Truncated.HomotopyCategory.homMk f.toTruncated)
          (SSet.Truncated.HomotopyCategory.homMk g.toTruncated)))) = _
  rw [SSet.Truncated.HomotopyCategory.BinaryProduct.inverse_map_mkHom_homMk_homMk]
  exact (congrArg (toFundamentalGroupoid (x ⟶[SSet.{u}] z)).map
      (SSet.mapHomotopyCategory_map_homMk (eComp SSet.{u} x y z)
        (Edge.ofTruncated (f.toTruncated.tensor g.toTruncated)))).trans
    (toFundamentalGroupoid_map_homMk _)

/-- The product on the fundamental groupoid of a Kan endomorphism space. -/
def enrichedEndomorphismGroupoidComp (x : D) [((x ⟶[SSet.{u}] x) : SSet.{u}).KanComplex] :
    let M := (x ⟶[SSet.{u}] x)
    M.FundamentalGroupoid × M.FundamentalGroupoid ⥤ M.FundamentalGroupoid :=
  enrichedGroupoidComp x x x

@[simp] theorem enrichedEndomorphismGroupoidComp_obj (x : D)
    [((x ⟶[SSet.{u}] x) : SSet.{u}).KanComplex] (a b : (x ⟶[SSet.{u}] x) _⦋0⦌) :
    (enrichedEndomorphismGroupoidComp x).obj (SSet.FundamentalGroupoid.mk a, SSet.FundamentalGroupoid.mk b) =
      SSet.FundamentalGroupoid.mk (enrichedEndomorphismComp a b) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem enrichedEndomorphismGroupoidComp_map_homMk (x : D)
    [((x ⟶[SSet.{u}] x) : SSet.{u}).KanComplex]
    {a b c d : (x ⟶[SSet.{u}] x) _⦋0⦌} (f : Edge a b) (g : Edge c d) :
    (enrichedEndomorphismGroupoidComp x).map
        (Prod.mkHom (FundamentalGroupoid.homMk f) (FundamentalGroupoid.homMk g)) =
      FundamentalGroupoid.homMk (enrichedEndomorphismEdgeComp f g) :=
  enrichedGroupoidComp_map_homMk x x x f g

private abbrev Ord (n : ℕ) := ULift.{u} (Fin (n + 1))
private abbrev Thick (n : ℕ) := SimplicialThickening (Ord.{u} n)
private abbrev node {n : ℕ} (i : Fin (n + 1)) : Thick.{u} n := ⟨ULift.up i⟩
private abbrev Path {n : ℕ} (i j : Thick.{u} n) := i ⟶ j

private abbrev endpoint {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j) : Path (node.{u} i) (node j) :=
  thickeningEndpointPath _ _ h

private def fromEndpoint {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j)
    (p : Path (node.{u} i) (node j)) : endpoint i j h ⟶ p :=
  InducedCategory.homMk (homOfLE (by
    change {ULift.up i, ULift.up j} ⊆ p.I
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨p.left, p.right⟩))

private def carry {A : SSet.{u}} {x y x' y' : D} (hx : x = x') (hy : y = y')
    (f : A ⟶ (x ⟶[SSet.{u}] y)) : A ⟶ (x' ⟶[SSet.{u}] y') :=
  hx ▸ hy ▸ f

/-- The mapping-space point of the literal endomorphism edge of a coherent
nerve, evaluated on the endpoint path of the ordinal thickening of [1]. -/
@[no_expose] def coherentNerveEndomorphismPoint {x : D} (e : (SimplicialNerve D) _⦋1⦌)
    (h₀ : e.obj ⟨ULift.up 0⟩ = x) (h₁ : e.obj ⟨ULift.up 1⟩ = x) :
    (x ⟶[SSet.{u}] x) _⦋0⦌ :=
  (carry h₀ h₁ (e.map ⟨ULift.up 0⟩ ⟨ULift.up 1⟩)).app (op ⦋0⦌)
    (nerveEquiv.symm (endpoint (0 : Fin 2) 1 (by decide)))

private theorem carry_precomp {A B : SSet.{u}} {x y x' y' : D}
    (hx : x = x') (hy : y = y') (f : A ⟶ B) (g : B ⟶ (x ⟶[SSet.{u}] y)) :
    carry hx hy (f ≫ g) = f ≫ carry hx hy g := by
  subst x' y'
  rfl

private theorem carry_lift_comp {A : SSet.{u}} {x y z x' y' z' : D}
    (hx : x = x') (hy : y = y') (hz : z = z')
    (f : A ⟶ (x ⟶[SSet.{u}] y)) (g : A ⟶ (y ⟶[SSet.{u}] z)) :
    carry hx hz (lift f g ≫ eComp SSet.{u} x y z) =
      lift (carry hx hy f) (carry hy hz g) ≫ eComp SSet.{u} x' y' z' := by
  subst x' y' z'
  rfl

private abbrev action (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D) (n : ℕ) :
    EnrichedFunctor SSet.{u} (Thick.{u} n) D :=
  F.app (op ⦋n⦌) (idemChainE n)

private theorem action_reindex (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n m : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (hf : StrictMono f) :
    (SimplicialThickening.functor f.uliftMap).comp SSet.{u} (action F n) = action F m := by
  let θ := SimplexCategory.mkHom f
  let : Mono θ := SimplexCategory.mono_iff_injective.mpr hf.injective
  have hθ : (Idem : SSet.{max u v}).map θ.op (idemChainE n) = idemChainE m :=
    (idem_mem_nonDegenerate_iff _).1
      ((show NonDegenerateClosedUnderFaces (Idem : SSet.{max u v}) from
        fun _ i _ h ↦ idem_δ_mem_nonDegenerate i h).map_mono θ
          ((idem_mem_nonDegenerate_iff _).2 rfl))
  have h := F.naturality_apply θ.op (idemChainE n)
  rw [hθ] at h
  exact h.symm

private abbrev base (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D) :=
  (action F 0).obj (node 0)

private theorem action_obj (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} (i : Thick.{u} n) : (action F n).obj i = base F := by
  let f : Fin 1 →o Fin (n + 1) := ⟨fun _ ↦ i.as.down, fun _ _ _ ↦ le_rfl⟩
  exact congrArg (fun G : EnrichedFunctor SSet.{u} (Thick.{u} 0) D ↦ G.obj (node 0))
    (action_reindex F f (fun a b h ↦ by omega))

private def labelMap (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} (i j : Thick.{u} n) : nerve (Path i j) ⟶ (base F ⟶[SSet.{u}] base F) :=
  carry (action_obj F i) (action_obj F j) ((action F n).map i j)

private theorem carriedMap_congr {n : ℕ} {F G : EnrichedFunctor SSet.{u} (Thick.{u} n) D}
    (h : F = G) (i j : Thick.{u} n) {x : D}
    (hFi : F.obj i = x) (hFj : F.obj j = x) (hGi : G.obj i = x) (hGj : G.obj j = x) :
    carry hFi hFj (F.map i j) = carry hGi hGj (G.map i j) := by
  subst G
  rfl

private theorem labelMap_face (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n m : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (hf : StrictMono f)
    (i j : Thick.{u} m) :
    nerveMap (SimplicialThickening.functorMap f.uliftMap i j) ≫
        labelMap F ⟨f.uliftMap i.as⟩ ⟨f.uliftMap j.as⟩ = labelMap F i j := by
  unfold labelMap
  rw [← carry_precomp]
  exact carriedMap_congr (action_reindex F f hf) i j _ _ _ _

private theorem labelMap_comp (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} (i j k : Thick.{u} n) {A : SSet.{u}}
    (p : A ⟶ nerve (Path i j)) (q : A ⟶ nerve (Path j k)) :
    lift p q ≫ eComp SSet.{u} i j k ≫ labelMap F i k =
      lift (p ≫ labelMap F i j) (q ≫ labelMap F j k) ≫
        eComp SSet.{u} (base F) (base F) (base F) := by
  unfold labelMap
  rw [← Category.assoc, ← carry_precomp, Category.assoc, (action F n).map_comp,
    lift_map_assoc, carry_lift_comp, carry_precomp, carry_precomp]

private abbrev point (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} {i j : Thick.{u} n} (p : Path i j) :=
  (labelMap F i j).app (op ⦋0⦌) (nerveEquiv.symm p)

private abbrev pathSimplex (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} {i j : Thick.{u} n} {p q : Path i j} (w : p ⟶ q) :=
  (labelMap F i j).app (op ⦋1⦌) (ComposableArrows.mk₁ w)

private theorem point_face (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n m : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (hf : StrictMono f)
    (i j : Thick.{u} m) (p : Path i j) :
    point F ((SimplicialThickening.functorMap f.uliftMap i j).obj p) = point F p := by
  have h := congrArg (fun g ↦ g.app (op ⦋0⦌) (ComposableArrows.mk₀ p))
    (labelMap_face F f hf i j)
  change (labelMap F _ _).app _ ((nerveMap (SimplicialThickening.functorMap f.uliftMap i j)).app (op ⦋0⦌) (ComposableArrows.mk₀ p)) = _ at h
  rw [nerveMap_app_mk₀] at h
  exact h

private theorem pathSimplex_face (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n m : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (hf : StrictMono f)
    (i j : Thick.{u} m) {p q : Path i j} (w : p ⟶ q) :
    pathSimplex F ((SimplicialThickening.functorMap f.uliftMap i j).map w) = pathSimplex F w := by
  have h := congrArg (fun g ↦ g.app (op ⦋1⦌) (ComposableArrows.mk₁ w))
    (labelMap_face F f hf i j)
  change (labelMap F _ _).app _ ((nerveMap (SimplicialThickening.functorMap f.uliftMap i j)).app (op ⦋1⦌) (ComposableArrows.mk₁ w)) = _ at h
  rw [nerveMap_app_mk₁] at h
  exact h

private theorem labelMap_app_comp (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} (i j k : Thick.{u} n) {m : ℕ} (p : (nerve (Path i j)) _⦋m⦌)
    (q : (nerve (Path j k)) _⦋m⦌) :
    (labelMap F i k).app _ ((eComp SSet.{u} i j k).app (op ⦋m⦌) (p, q)) =
      (eComp SSet.{u} (base F) (base F) (base F)).app _
        ((labelMap F i j).app _ p, (labelMap F j k).app _ q) := by
  let a := SSet.yonedaEquiv.symm p
  let b := SSet.yonedaEquiv.symm q
  have ha : SSet.yonedaEquiv a = p := Equiv.apply_symm_apply _ _
  have hb : SSet.yonedaEquiv b = q := Equiv.apply_symm_apply _ _
  have h := congrArg (fun f ↦ f.app (op ⦋m⦌) (SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u}))))
    (labelMap_comp F i j k a b)
  change (labelMap F i k).app _ ((eComp SSet.{u} i j k).app _
      (SSet.yonedaEquiv a, SSet.yonedaEquiv b)) =
    (eComp SSet.{u} (base F) (base F) (base F)).app _
      ((labelMap F i j).app _ (SSet.yonedaEquiv a),
        (labelMap F j k).app _ (SSet.yonedaEquiv b)) at h
  simpa only [ha, hb] using h

private theorem point_comp (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} {i j k : Thick.{u} n} (p : Path i j) (q : Path j k) :
    point F (p ≫ q) = enrichedEndomorphismComp (point F p) (point F q) := by
  have h := labelMap_app_comp F i j k (ComposableArrows.mk₀ p) (ComposableArrows.mk₀ q)
  rw [show (eComp SSet.{u} i j k).app (op ⦋0⦌) (ComposableArrows.mk₀ p, ComposableArrows.mk₀ q)
    = ComposableArrows.mk₀ (p ≫ q) from
      ComposableArrows.ext₀ rfl] at h
  exact h

private theorem pathSimplex_comp (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} {i j k : Thick.{u} n} {p p' : Path i j} {q q' : Path j k}
    (a : p ⟶ p') (b : q ⟶ q') :
    pathSimplex F ((SimplicialThickening.compFunctor i j k).map
      (show (p, q) ⟶ (p', q') from (a, b))) =
      (eComp SSet.{u} (base F) (base F) (base F)).app (op ⦋1⦌)
        (pathSimplex F a, pathSimplex F b) := by
  have h := labelMap_app_comp F i j k (ComposableArrows.mk₁ a) (ComposableArrows.mk₁ b)
  rw [show (eComp SSet.{u} i j k).app (op ⦋1⦌) (ComposableArrows.mk₁ a, ComposableArrows.mk₁ b)
    = ComposableArrows.mk₁ ((SimplicialThickening.compFunctor i j k).map
      (show (p, q) ⟶ (p', q') from (a, b))) from
        ComposableArrows.ext₁ rfl rfl (InducedCategory.hom_ext (Subsingleton.elim _ _))] at h
  exact h

private theorem pathSimplex_id (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} {i j : Thick.{u} n} (p : Path i j) :
    pathSimplex F (𝟙 p) = (SSet.Edge.id (point F p)).edge := by
  change ((nerve.edgeMk (𝟙 p)).map (labelMap F i j)).edge = _
  simpa only [nerve.edgeMk_id] using
    congrArg SSet.Edge.edge (SSet.Edge.map_id (nerveEquiv.symm p) (labelMap F i j))


private abbrev spine {n : ℕ} (i j k : Fin (n + 1)) (h : i ≤ j) (h' : j ≤ k) :
    Path (node.{u} i) (node k) :=
  endpoint i j h ≫ endpoint j k h'

private def edgeEmbedding {n : ℕ} (i j : Fin (n + 1)) (h : i < j) : Fin 2 →o Fin (n + 1) :=
  ⟨![i, j], (show StrictMono (![i, j] : Fin 2 → Fin (n + 1)) from by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all).monotone⟩

private def triangleEmbedding {n : ℕ} (i j k : Fin (n + 1)) (h : i < j) (h' : j < k) :
    Fin 3 →o Fin (n + 1) :=
  ⟨![i, j, k], (show StrictMono (![i, j, k] : Fin 3 → Fin (n + 1)) from by
    have h'' := h.trans h'
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all).monotone⟩

private theorem endpoint_map {n m : ℕ} (f : Fin (m + 1) →o Fin (n + 1))
    (i j : Fin (m + 1)) (h : i ≤ j) :
    (SimplicialThickening.functorMap f.uliftMap (node.{u} i) (node j)).obj (endpoint i j h) =
      endpoint (f i) (f j) (f.monotone h) := by
  apply SimplicialThickening.Path.ext
  change f.uliftMap '' {ULift.up i, ULift.up j} = {ULift.up (f i), ULift.up (f j)}
  rw [Set.image_insert_eq, Set.image_singleton]
  rfl

private theorem spine_map {n m : ℕ} (f : Fin (m + 1) →o Fin (n + 1))
    (i j k : Fin (m + 1)) (h : i ≤ j) (h' : j ≤ k) :
    (SimplicialThickening.functorMap f.uliftMap (node.{u} i) (node k)).obj (spine i j k h h') =
      spine (f i) (f j) (f k) (f.monotone h) (f.monotone h') := by
  have hu (a : Path (node.{u} i) (node j)) (b : Path (node.{u} j) (node k)) :
      (SimplicialThickening.functorMap f.uliftMap (node.{u} i) (node k)).obj (a ≫ b) =
        (SimplicialThickening.functorMap f.uliftMap (node.{u} i) (node j)).obj a ≫
          (SimplicialThickening.functorMap f.uliftMap (node.{u} j) (node k)).obj b := by
    apply SimplicialThickening.Path.ext
    exact Set.image_union f.uliftMap a.I b.I
  change _ = endpoint (f i) (f j) _ ≫ endpoint (f j) (f k) _
  rw [hu, endpoint_map, endpoint_map]
  rfl

private abbrev edgePoint (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D) :=
  point F (endpoint (0 : Fin 2) 1 (by decide))

private theorem point_endpoint (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} {i j : Fin (n + 1)} (h : i < j) :
    point F (endpoint i j h.le) = edgePoint F := by
  let f := edgeEmbedding i j h
  have hf : StrictMono f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f, edgeEmbedding]
  have hpt := point_face F f hf (node 0) (node 1) (endpoint (0 : Fin 2) 1 (by decide))
  rw [endpoint_map] at hpt
  exact hpt

private abbrev triangleSimplex (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D) :=
  pathSimplex F (fromEndpoint (by decide) (spine (0 : Fin 3) 1 2 (by decide) (by decide)))

private theorem pathSimplex_triangle (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} {i j k : Fin (n + 1)} (h : i < j) (h' : j < k) :
    pathSimplex F (fromEndpoint (h.trans h').le (spine i j k h.le h'.le)) = triangleSimplex F := by
  let f := triangleEmbedding i j k h h'
  have hf : StrictMono f := by
    have h'' := h.trans h'
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f, triangleEmbedding]
  let w := fromEndpoint (by decide) (spine (0 : Fin 3) 1 2 (by decide) (by decide))
  let T := SimplicialThickening.functorMap f.uliftMap (node.{u} 0) (node 2)
  have hs : T.obj (endpoint (0 : Fin 3) 2 (by decide)) = endpoint i k (h.trans h').le :=
    endpoint_map f 0 2 (by decide)
  have ht : T.obj (spine (0 : Fin 3) 1 2 (by decide) (by decide)) = spine i j k h.le h'.le :=
    spine_map f 0 1 2 (by decide) (by decide)
  have hh := pathSimplex_face F f hf (node 0) (node 2) w
  have hm : ComposableArrows.mk₁ (T.map w) =
      ComposableArrows.mk₁ (fromEndpoint (h.trans h').le (spine i j k h.le h'.le)) :=
    ComposableArrows.ext₁ hs ht (InducedCategory.hom_ext (Subsingleton.elim _ _))
  exact (congrArg (fun s ↦ (labelMap F (node i) (node k)).app (op ⦋1⦌) s) hm).symm.trans hh

private def pathEdge (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} {i j : Thick.{u} n} {p q : Path i j} (w : p ⟶ q) :
    Edge (point F p) (point F q) := (nerve.edgeMk w).map (labelMap F i j)

private theorem label_composite (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} {i j : Thick.{u} n} {p q r : Path i j} (a : p ⟶ q) (b : q ⟶ r) :
    FundamentalGroupoid.homMk (pathEdge F a) ≫ FundamentalGroupoid.homMk (pathEdge F b) =
      FundamentalGroupoid.homMk (pathEdge F (a ≫ b)) := by
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff a b (a ≫ b)).2 rfl
  exact (t.map (labelMap F i j)).homMk_comp


private theorem pathSimplex_of_path_eq (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} {i j : Thick.{u} n} {p q p' q' : Path i j}
    (a : p ⟶ q) (b : p' ⟶ q') (hp : p = p') (hq : q = q') :
    pathSimplex F a = pathSimplex F b :=
  congrArg (fun s ↦ (labelMap F i j).app (op ⦋1⦌) s)
    (ComposableArrows.ext₁ hp hq (InducedCategory.hom_ext (Subsingleton.elim _ _)))

private theorem homMk_composite_of_path {M : SSet.{u}} {P : Type u} [Category P]
    (f : nerve P ⟶ M) {p q r : P} (a : p ⟶ q) (b : q ⟶ r)
    {x y z : M _⦋0⦌} (e : Edge x y) (e' : Edge y z) (e'' : Edge x z)
    (ha : e.edge = (f.app (op ⦋1⦌)) (ComposableArrows.mk₁ a))
    (hb : e'.edge = (f.app (op ⦋1⦌)) (ComposableArrows.mk₁ b))
    (hab : e''.edge = (f.app (op ⦋1⦌)) (ComposableArrows.mk₁ (a ≫ b))) :
    FundamentalGroupoid.homMk e ≫ FundamentalGroupoid.homMk e' =
      FundamentalGroupoid.homMk e'' := by
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff a b (a ≫ b)).2 rfl
  let t' := t.map f
  exact (show Edge.CompStruct e e' e'' from
    ⟨t'.simplex, t'.d₂.trans ha.symm, t'.d₀.trans hb.symm, t'.d₁.trans hab.symm⟩).homMk_comp

set_option backward.isDefEq.respectTransparency false in
private theorem homMk_comp_eqToHom {M : SSet.{u}} {p q r : M _⦋0⦌}
    (e : Edge p q) (f : Edge p r) (h : q = r) (he : e.edge = f.edge) :
    FundamentalGroupoid.homMk e ≫ eqToHom (congrArg (SSet.FundamentalGroupoid.mk (X := M)) h) =
      FundamentalGroupoid.homMk f := by
  subst r
  rw [Edge.ext he, eqToHom_refl, Category.comp_id]

private def triangleEdge (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D) :
    Edge (edgePoint F) (enrichedEndomorphismComp (edgePoint F) (edgePoint F)) := by
  let p := fromEndpoint (by decide) (spine (0 : Fin 3) 1 2 (by decide) (by decide))
  refine Edge.mk (pathEdge F p).edge ((pathEdge F p).src_eq.trans ?_) ((pathEdge F p).tgt_eq.trans ?_)
  · exact point_endpoint F (by decide : (0 : Fin 3) < 2)
  · rw [spine, point_comp, point_endpoint F (by decide : (0 : Fin 3) < 1),
      point_endpoint F (by decide : (1 : Fin 3) < 2)]

set_option backward.isDefEq.respectTransparency false in
private theorem triangleEdge_coherence (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D) :
    let a := edgePoint F
    FundamentalGroupoid.homMk (enrichedEndomorphismEdgeComp (triangleEdge F) (Edge.id a)) ≫
        eqToHom (congrArg (SSet.FundamentalGroupoid.mk (X := base F ⟶[SSet.{u}] base F))
          (enrichedEndomorphismComp_assoc a a a)) =
      FundamentalGroupoid.homMk (enrichedEndomorphismEdgeComp (Edge.id a) (triangleEdge F)) := by
  dsimp only
  let a := edgePoint F
  let e := triangleEdge F
  let l := enrichedEndomorphismEdgeComp e (Edge.id a)
  let r := enrichedEndomorphismEdgeComp (Edge.id a) e
  let e₀₁ := endpoint (0 : Fin 4) 1 (by decide)
  let e₁₃ := endpoint (1 : Fin 4) 3 (by decide)
  let e₀₂ := endpoint (0 : Fin 4) 2 (by decide)
  let e₂₃ := endpoint (2 : Fin 4) 3 (by decide)
  let s₁₂₃ := spine (1 : Fin 4) 2 3 (by decide) (by decide)
  let s₀₁₂ := spine (0 : Fin 4) 1 2 (by decide) (by decide)
  let s₀₁₃ := spine (0 : Fin 4) 1 3 (by decide) (by decide)
  let s₀₂₃ := spine (0 : Fin 4) 2 3 (by decide) (by decide)
  let u₁ := fromEndpoint (by decide) s₀₁₃
  let u₂ := fromEndpoint (by decide) s₀₂₃
  let v₁ := (SimplicialThickening.compFunctor (node 0) (node 1) (node 3)).map
    (show (e₀₁, e₁₃) ⟶ (e₀₁, s₁₂₃) from (𝟙 e₀₁, fromEndpoint (by decide) s₁₂₃))
  let v₂ := (SimplicialThickening.compFunctor (node 0) (node 2) (node 3)).map
    (show (e₀₂, e₂₃) ⟶ (s₀₁₂, e₂₃) from (fromEndpoint (by decide) s₀₁₂, 𝟙 e₂₃))
  have ha : s₀₁₂ ≫ e₂₃ = e₀₁ ≫ s₁₂₃ := Category.assoc _ _ _
  let v₂' := v₂ ≫ eqToHom ha
  have h₁ : pathSimplex F u₁ = e.edge :=
    pathSimplex_triangle F (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3)
  have h₂ : pathSimplex F u₂ = e.edge :=
    pathSimplex_triangle F (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)
  have hr : pathSimplex F v₁ = r.edge := by
    unfold v₁
    rw [pathSimplex_comp, pathSimplex_id, pathSimplex_triangle F
      (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)]
    change (eComp SSet.{u} (base F) (base F) (base F)).app (op ⦋1⦌)
      ((Edge.id (point F e₀₁)).edge, e.edge) = r.edge
    rw [point_endpoint F (by decide : (0 : Fin 4) < 1)]
    rfl
  have hl : pathSimplex F v₂ = l.edge := by
    unfold v₂
    rw [pathSimplex_comp, pathSimplex_id, pathSimplex_triangle F
      (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2)]
    change (eComp SSet.{u} (base F) (base F) (base F)).app (op ⦋1⦌)
      (e.edge, (Edge.id (point F e₂₃)).edge) = l.edge
    rw [point_endpoint F (by decide : (2 : Fin 4) < 3)]
    rfl
  let l' : Edge (enrichedEndomorphismComp a a)
      (enrichedEndomorphismComp a (enrichedEndomorphismComp a a)) :=
    Edge.mk l.edge l.src_eq (l.tgt_eq.trans (enrichedEndomorphismComp_assoc a a a))
  have hl' : pathSimplex F v₂' = l'.edge :=
    (pathSimplex_of_path_eq F v₂' v₂ rfl ha.symm).trans hl
  have heq : u₁ ≫ v₁ = u₂ ≫ v₂' := InducedCategory.hom_ext (Subsingleton.elim _ _)
  let diag := pathEdge F (u₁ ≫ v₁)
  have hs : point F (endpoint (0 : Fin 4) 3 (by decide)) = a :=
    point_endpoint F (by decide : (0 : Fin 4) < 3)
  have ht : point F (e₀₁ ≫ s₁₂₃) = enrichedEndomorphismComp a (enrichedEndomorphismComp a a) := by
    dsimp only [s₁₂₃, spine]
    rw [point_comp, point_comp, point_endpoint F (by decide : (0 : Fin 4) < 1),
      point_endpoint F (by decide : (1 : Fin 4) < 2),
      point_endpoint F (by decide : (2 : Fin 4) < 3)]
  let diag' : Edge a (enrichedEndomorphismComp a (enrichedEndomorphismComp a a)) :=
    Edge.mk diag.edge (diag.src_eq.trans hs) (diag.tgt_eq.trans ht)
  have hR := homMk_composite_of_path (labelMap F (node 0) (node 3)) u₁ v₁ e r diag'
    h₁.symm hr.symm rfl
  have hL := homMk_composite_of_path (labelMap F (node 0) (node 3)) u₂ v₂' e l' diag'
    h₂.symm hl'.symm (congrArg (pathSimplex F) heq)
  have hcancel : FundamentalGroupoid.homMk l' = FundamentalGroupoid.homMk r :=
    (cancel_epi (FundamentalGroupoid.homMk e)).1 (hL.trans hR.symm)
  exact (homMk_comp_eqToHom l l' (enrichedEndomorphismComp_assoc a a a) rfl).trans hcancel


set_option backward.isDefEq.respectTransparency false in
/-- The condition on the isomorphism from [e] to [e] ∘ [e] in HTT Proposition
4.4.5.20. Both whiskerings use the product induced by enriched composition. -/
def HasCoherentIdempotentTriangle {x : D} [((x ⟶[SSet.{u}] x) : SSet.{u}).KanComplex]
    (a : (x ⟶[SSet.{u}] x) _⦋0⦌) : Prop :=
  let p := SSet.FundamentalGroupoid.mk a
  let q := SSet.FundamentalGroupoid.mk (enrichedEndomorphismComp a a)
  let comp := enrichedEndomorphismGroupoidComp x
  ∃ h : p ≅ q,
    comp.map (Prod.mkHom h.hom (𝟙 p)) ≫
        eqToHom (congrArg (SSet.FundamentalGroupoid.mk (X := x ⟶[SSet.{u}] x))
          (enrichedEndomorphismComp_assoc a a a)) =
      comp.map (Prod.mkHom (𝟙 p) h.hom)

set_option backward.isDefEq.respectTransparency false in
/-- The forward implication of HTT Proposition 4.4.5.20 in the coherent nerve.
The isomorphism is the class of the long Hom edge of the nondegenerate
2-simplex of Idem. The associator identifies the two iterated compositions. -/
theorem exists_coherentNerveEndomorphismIso_of_idem_extension {x : D}
    [((x ⟶[SSet.{u}] x) : SSet.{u}).KanComplex]
    (e : (SimplicialNerve D) _⦋1⦌) (h₀ : e.obj ⟨ULift.up 0⟩ = x) (h₁ : e.obj ⟨ULift.up 1⟩ = x)
    (he : ∃ F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D,
      SSet.yonedaEquiv.symm (idemChainE 1) ≫ F = SSet.yonedaEquiv.symm e) :
    HasCoherentIdempotentTriangle (coherentNerveEndomorphismPoint e h₀ h₁) := by
  obtain ⟨F, hF⟩ := he
  have heq : action F 1 = e := by
    have h := congrArg SSet.yonedaEquiv hF
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h
  subst e
  have hx : x = base F := h₀.symm.trans (action_obj F (node 0))
  subst hx
  change ∃ h : SSet.FundamentalGroupoid.mk (edgePoint F) ≅
      SSet.FundamentalGroupoid.mk (enrichedEndomorphismComp (edgePoint F) (edgePoint F)), _
  refine ⟨asIso (SSet.FundamentalGroupoid.homMk (triangleEdge F)), ?_⟩
  let p := SSet.FundamentalGroupoid.mk (edgePoint F)
  let h := SSet.FundamentalGroupoid.homMk (triangleEdge F)
  change (enrichedEndomorphismGroupoidComp (base F)).map (Prod.mkHom h (𝟙 p)) ≫ _ =
    (enrichedEndomorphismGroupoidComp (base F)).map (Prod.mkHom (𝟙 p) h)
  rw [← SSet.FundamentalGroupoid.homMk_id (edgePoint F),
    enrichedEndomorphismGroupoidComp_map_homMk, enrichedEndomorphismGroupoidComp_map_homMk]
  exact triangleEdge_coherence F

/-- Objects of the singular enrichment in the Book's coherent realization model. -/
abbrev coherentRealizationMappingCategory (C : SSet.{u}) :=
  ForgetEnrichment SSet.{u} (singularEnrichment (topologicalCoherentRealization.obj C))

/-- The object of the coherent realization model corresponding to the actual vertex. -/
def coherentRealizationMappingObject {C : SSet.{u}} (x : C _⦋0⦌) :
    coherentRealizationMappingCategory C :=
  ((topologicalCoherentRealizationAdjunction.unit.app C).app (op ⦋0⦌) x).obj
    ⟨ULift.up 0⟩

instance {C : SSet.{u}} (x : C _⦋0⦌) :
    (coherentRealizationMappingObject x ⟶[SSet.{u}] coherentRealizationMappingObject x).KanComplex :=
  singularEnrichmentHom_kanComplex _ _ _

private theorem realizationEdge_endpoint {C : SSet.{u}} {x : C _⦋0⦌} (e : Edge x x)
    (i : Fin 2) :
    ((topologicalCoherentRealizationAdjunction.unit.app C).app (op ⦋1⦌) e.edge).obj
      ⟨ULift.up i⟩ = coherentRealizationMappingObject x := by
  let η := topologicalCoherentRealizationAdjunction.unit.app C
  have face (d : Fin 2) :
      (((topologicalNerve (topologicalCoherentRealization.obj C)).δ d (η.app (op ⦋1⦌) e.edge))).obj
        ⟨ULift.up 0⟩ = (η.app (op ⦋0⦌) (C.δ d e.edge)).obj ⟨ULift.up 0⟩ :=
    congrArg (fun v : (topologicalNerve (topologicalCoherentRealization.obj C)) _⦋0⦌ ↦
      v.obj ⟨ULift.up 0⟩) (η.naturality_apply (SimplexCategory.δ d).op e.edge).symm
  fin_cases i
  · exact (face 1).trans (congrArg coherentRealizationMappingObject e.src_eq)
  · exact (face 0).trans (congrArg coherentRealizationMappingObject e.tgt_eq)

/-- The point representing the actual edge in the Book's coherent realization
model of the endomorphism space. -/
@[no_expose] def coherentRealizationEndomorphismPoint {C : SSet.{u}} {x : C _⦋0⦌} (e : Edge x x) :
    (coherentRealizationMappingObject x ⟶[SSet.{u}] coherentRealizationMappingObject x) _⦋0⦌ :=
  coherentNerveEndomorphismPoint
    ((topologicalCoherentRealizationAdjunction.unit.app C).app (op ⦋1⦌) e.edge)
    (realizationEdge_endpoint e 0) (realizationEdge_endpoint e 1)

set_option backward.isDefEq.respectTransparency false in
/-- An actual extension of an edge to Idem gives the coherent isomorphism
in the endomorphism mapping groupoid of the canonical coherent realization
model. The realization unit is a categorical equivalence by
`topologicalCoherentRealizationUnit_isCategoricalEquivalence`. -/
theorem hasCoherentIdempotentTriangle_of_idem_extension {C : SSet.{u}} {x : C _⦋0⦌}
    (e : Edge x x) (he : ∃ F : (Idem : SSet.{u}) ⟶ C,
      SSet.yonedaEquiv.symm (idemChainE 1) ≫ F = SSet.yonedaEquiv.symm e.edge) :
    HasCoherentIdempotentTriangle (coherentRealizationEndomorphismPoint e) := by
  obtain ⟨F, hF⟩ := he
  let η := topologicalCoherentRealizationAdjunction.unit.app C
  apply exists_coherentNerveEndomorphismIso_of_idem_extension
  refine ⟨F ≫ η, ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← Category.assoc, hF, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]
  rfl


open LeanFormalizations.Quasicategories.SimplicialSquareGluing in
/-- Recover the literal square in the Kan mapping space from the equality
of the two composites. The four actual boundary edges are retained. -/
theorem exists_mappingSpaceSquare_of_fundamentalGroupoid_commutes {M : SSet.{u}} [M.KanComplex]
    {a b c d : M _⦋0⦌} (f : Edge a b) (g : Edge b d) (h : Edge a c) (k : Edge c d)
    (hc : SSet.FundamentalGroupoid.homMk f ≫ SSet.FundamentalGroupoid.homMk g =
      SSet.FundamentalGroupoid.homMk h ≫ SSet.FundamentalGroupoid.homMk k) :
    ∃ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ M,
      SSet.ι₀ ≫ s = SSet.yonedaEquiv.symm f.edge ∧
      leftCylinderEndpoint 1 Δ[1] ≫ s = SSet.yonedaEquiv.symm g.edge ∧
      leftCylinderEndpoint 0 Δ[1] ≫ s = SSet.yonedaEquiv.symm h.edge ∧
      SSet.ι₁ ≫ s = SSet.yonedaEquiv.symm k.edge := by
  let H := fromFundamentalGroupoid M
  have hc' := congrArg H.map hc
  simp only [Functor.map_comp, fromFundamentalGroupoid_map_homMk, H] at hc'
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom
    (SSet.HomotopyCategory.homMk f ≫ SSet.HomotopyCategory.homMk g)
  obtain ⟨t₁⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq he.symm
  obtain ⟨t₂⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq (hc'.symm.trans he.symm)
  let v₁ := SSet.yonedaEquiv.symm t₁.simplex
  let v₂ := SSet.yonedaEquiv.symm t₂.simplex
  have hv : stdSimplex.δ 1 ≫ v₁ = stdSimplex.δ 1 ≫ v₂ := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, t₁.d₁, t₂.d₁]
  refine ⟨glue v₁ v₂ hv, ?_, ?_, ?_, ?_⟩
  · rw [horizontal0_glue, stdSimplex.δ_comp_yonedaEquiv_symm, t₁.d₂]
  · rw [vertical1_glue, stdSimplex.δ_comp_yonedaEquiv_symm, t₁.d₀]
  · rw [vertical0_glue, stdSimplex.δ_comp_yonedaEquiv_symm, t₂.d₂]
  · rw [horizontal1_glue, stdSimplex.δ_comp_yonedaEquiv_symm, t₂.d₀]


open LeanFormalizations.Quasicategories.SimplicialSquareGluing in
set_option backward.isDefEq.respectTransparency false in
/-- The coherent isomorphism supplies the literal square in the endomorphism
space. Its lower edges are the same representative of the isomorphism, and
its upper edges are the two whiskerings of that representative. -/
theorem exists_mappingSpaceSquare_of_coherentIdempotentTriangle {x : D}
    [((x ⟶[SSet.{u}] x) : SSet.{u}).KanComplex] {a : (x ⟶[SSet.{u}] x) _⦋0⦌}
    (h : HasCoherentIdempotentTriangle a) :
    ∃ (t : Edge a (enrichedEndomorphismComp a a))
      (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (x ⟶[SSet.{u}] x)),
      SSet.ι₀ ≫ s = SSet.yonedaEquiv.symm t.edge ∧
      leftCylinderEndpoint 1 Δ[1] ≫ s =
        SSet.yonedaEquiv.symm (enrichedEndomorphismEdgeComp t (Edge.id a)).edge ∧
      leftCylinderEndpoint 0 Δ[1] ≫ s = SSet.yonedaEquiv.symm t.edge ∧
      SSet.ι₁ ≫ s =
        SSet.yonedaEquiv.symm (enrichedEndomorphismEdgeComp (Edge.id a) t).edge := by
  let M := (x ⟶[SSet.{u}] x)
  obtain ⟨j, hj⟩ := h
  obtain ⟨t, ht⟩ := exists_edge_of_homotopyCategory_hom ((fromFundamentalGroupoid M).map j.hom)
  have hF : fromFundamentalGroupoid M ⋙ toFundamentalGroupoid M = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (homotopyCategoryIsoFundamentalGroupoid M).inv_hom_id
  have ht' : SSet.FundamentalGroupoid.homMk t = j.hom := by
    have he : (fromFundamentalGroupoid M).map (SSet.FundamentalGroupoid.homMk t) =
        (fromFundamentalGroupoid M).map j.hom :=
      (fromFundamentalGroupoid_map_homMk t).trans ht
    have h₁ := CategoryTheory.Functor.congr_hom hF (SSet.FundamentalGroupoid.homMk t)
    have h₂ := CategoryTheory.Functor.congr_hom hF j.hom
    change (toFundamentalGroupoid M).map
      ((fromFundamentalGroupoid M).map (SSet.FundamentalGroupoid.homMk t)) =
        eqToHom (rfl : SSet.FundamentalGroupoid.mk a = _) ≫
          SSet.FundamentalGroupoid.homMk t ≫ eqToHom (rfl : _ = _) at h₁
    change (toFundamentalGroupoid M).map ((fromFundamentalGroupoid M).map j.hom) =
      eqToHom (rfl : SSet.FundamentalGroupoid.mk a = _) ≫ j.hom ≫ eqToHom (rfl : _ = _) at h₂
    rw [he] at h₁
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h₁.symm.trans h₂
  let l := enrichedEndomorphismEdgeComp t (Edge.id a)
  let r := enrichedEndomorphismEdgeComp (Edge.id a) t
  let l' : Edge (enrichedEndomorphismComp a a)
      (enrichedEndomorphismComp a (enrichedEndomorphismComp a a)) :=
    Edge.mk l.edge l.src_eq (l.tgt_eq.trans (enrichedEndomorphismComp_assoc a a a))
  change (enrichedEndomorphismGroupoidComp x).map
      (Prod.mkHom j.hom (𝟙 (SSet.FundamentalGroupoid.mk a))) ≫ _ =
    (enrichedEndomorphismGroupoidComp x).map (Prod.mkHom (𝟙 (SSet.FundamentalGroupoid.mk a)) j.hom) at hj
  rw [← ht', ← SSet.FundamentalGroupoid.homMk_id a, enrichedEndomorphismGroupoidComp_map_homMk,
    enrichedEndomorphismGroupoidComp_map_homMk] at hj
  have hl : SSet.FundamentalGroupoid.homMk l' = SSet.FundamentalGroupoid.homMk r :=
    (homMk_comp_eqToHom l l' (enrichedEndomorphismComp_assoc a a a) rfl).symm.trans hj
  obtain ⟨s, hs⟩ := exists_mappingSpaceSquare_of_fundamentalGroupoid_commutes t l' t r
    (congrArg (SSet.FundamentalGroupoid.homMk t ≫ ·) hl)
  exact ⟨t, s, hs⟩


open MorphismProperty CartesianMonoidalCategory in
/-- A full boundary can be lifted across a categorical equivalence of
quasicategories, together with a coherent homotopy to the specified target
simplex that is constant on the prescribed boundary. -/
theorem exists_simplex_filling_boundary_with_coherentHomotopy
    {C Q : SSet.{u}} [C.Quasicategory] [Q.Quasicategory]
    {f : C ⟶ Q} (hf : SimplicialMap.IsCategoricalEquivalence f)
    {n : ℕ} (b : (∂Δ[n] : SSet.{u}) ⟶ C) (t : (Δ[n] : SSet.{u}) ⟶ Q)
    (ht : (boundary n).ι ≫ t = b ≫ f) :
    ∃ s : (Δ[n] : SSet.{u}) ⟶ C, (boundary n).ι ≫ s = b ∧
      ∃ H : (Δ[n] : SSet.{u}) ⊗ coherentIso.{u} ⟶ Q,
        lift (𝟙 (Δ[n] : SSet.{u})) (SSet.const coherentIso.x₀) ≫ H = s ≫ f ∧
        lift (𝟙 (Δ[n] : SSet.{u})) (SSet.const coherentIso.x₁) ≫ H = t ∧
        ((boundary n).ι ▷ coherentIso.{u}) ≫ H = fst _ _ ≫ b ≫ f := by
  let F := factorizationData (monomorphisms SSet.{u}) trivialKanFibrations f
  have hp : (monomorphisms SSet.{u}).rlp F.p := by
    rw [SSet.rlp_monomorphisms]
    exact F.hp
  let : InnerFibration F.p := ⟨fun _ _ j hj ↦ hp j (innerHornInclusions_le_monomorphisms j hj)⟩
  let : F.Z.Quasicategory := quasicategory_of_innerFibration F.p
  have hcomp : SimplicialMap.IsCategoricalEquivalence (F.i ≫ F.p) := by
    rw [F.fac]
    exact hf
  have hi := (SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms hp).of_postcomp hcomp
  obtain ⟨r, hr, H, h₀, h₁, hH⟩ := exists_coherentDeformationRetraction_of_categoricalAnodyneExtension
    (show categoricalAnodyneExtensions F.i from ⟨F.hi, hi.categoricalEquivalences⟩)
  have sq : CommSq (b ≫ F.i) (boundary n).ι F.p t := by
    constructor
    rw [Category.assoc, F.fac, ht]
  obtain ⟨l⟩ := ((hp _ (inferInstance : Mono (boundary n).ι)).sq_hasLift sq).exists_lift
  refine ⟨l.l ≫ r, by rw [← Category.assoc, l.fac_left, Category.assoc, hr, Category.comp_id],
    (l.l ▷ coherentIso.{u}) ≫ H ≫ F.p, ?_, ?_, ?_⟩
  · have h : lift l.l (SSet.const coherentIso.x₀) =
        l.l ≫ lift (𝟙 F.Z) (SSet.const coherentIso.x₀) := by simp [SSet.comp_const]
    rw [lift_whiskerRight_assoc, Category.id_comp, h, Category.assoc, reassoc_of% h₀,
      Category.assoc, F.fac]
  · have h : lift l.l (SSet.const coherentIso.x₁) =
        l.l ≫ lift (𝟙 F.Z) (SSet.const coherentIso.x₁) := by simp [SSet.comp_const]
    rw [lift_whiskerRight_assoc, Category.id_comp, h, Category.assoc, reassoc_of% h₁, l.fac_right]
  · rw [← comp_whiskerRight_assoc, l.fac_left, comp_whiskerRight_assoc,
      reassoc_of% hH, whiskerRight_fst_assoc, F.fac]


open CoherentNerveBoundaryFillers in
/-- Filling the actual simplex boundary in a quasicategory is equivalent to
filling its endpoint cubical boundary in the canonical coherent nerve model.
For the compatibility of the two cones in HTT Proposition 4.4.5.20, take
m = 2 and let the fixed boundary consist of their four prescribed faces. -/
theorem exists_simplex_filling_boundary_iff_coherentRealization_cube
    {C : SSet.{u}} [C.Quasicategory] {m : ℕ} (b : (∂Δ[m + 1] : SSet.{u}) ⟶ C) :
    (∃ s : (Δ[m + 1] : SSet.{u}) ⟶ C, (boundary (m + 1)).ι ≫ s = b) ↔
      Nonempty (CubeFillers (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C))
        (b ≫ topologicalCoherentRealizationAdjunction.unit.app C)) := by
  let η := topologicalCoherentRealizationAdjunction.unit.app C
  let : ((topologicalCoherentRealization ⋙ topologicalNerveFunctor).obj C).Quasicategory :=
    topologicalNerve_quasicategory _
  let E := fillerEquiv (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C))
    (b ≫ η)
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨E ⟨s ≫ η, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η) hs)⟩⟩
  · rintro ⟨t⟩
    obtain ⟨s, hs, _⟩ := exists_simplex_filling_boundary_with_coherentHomotopy (C := C)
      (topologicalCoherentRealizationUnit_isCategoricalEquivalence C) b (E.symm t).val (E.symm t).prop
    exact ⟨s, hs⟩


section Triangle

open CoherentNerveBoundaryFillers

/-- An endpoint of the actual interval in the long Hom of a triangle.
The face index `1` selects the direct edge and `0` selects the composite. -/
@[no_expose] def coherentNerveTriangleEndpoint {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 2) :
    (endpointHom b) _⦋0⦌ :=
  SSet.yonedaEquiv (boundary.ι i ≫ simplicialIntervalCubeBoundaryIso.hom ≫ endpointBoundaryMap b)

/-- The edge in the boundary's long Hom represented by a literal triangle. -/
@[no_expose] def coherentNerveTriangleEdge {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (t : NerveFillers b) :
    Edge (coherentNerveTriangleEndpoint b 1) (coherentNerveTriangleEndpoint b 0) := by
  let p := simplicialIntervalCubeIso.hom ≫ (endpointFiller b t).val
  have h (i : Fin 2) : stdSimplex.δ i ≫ p =
      boundary.ι i ≫ simplicialIntervalCubeBoundaryIso.hom ≫ endpointBoundaryMap b := by
    rw [← boundary.ι_ι, Category.assoc, ← Category.assoc (boundary 1).ι,
      ← simplicialIntervalCubeBoundaryIso_ι, Category.assoc, (endpointFiller b t).prop]
  refine ⟨SSet.yonedaEquiv p, ?_, ?_⟩
  · change (endpointHom b).δ 1 (SSet.yonedaEquiv p) = coherentNerveTriangleEndpoint b 1
    have hh := congrArg SSet.yonedaEquiv (h 1)
    rw [← Equiv.symm_apply_apply SSet.yonedaEquiv p, stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.apply_symm_apply] at hh
    simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, coherentNerveTriangleEndpoint] using hh
  · change (endpointHom b).δ 0 (SSet.yonedaEquiv p) = coherentNerveTriangleEndpoint b 0
    have hh := congrArg SSet.yonedaEquiv (h 0)
    rw [← Equiv.symm_apply_apply SSet.yonedaEquiv p, stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.apply_symm_apply] at hh
    simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, coherentNerveTriangleEndpoint] using hh

private theorem exists_triangle_of_edge {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D)
    (e : Edge (coherentNerveTriangleEndpoint b 1) (coherentNerveTriangleEndpoint b 0)) :
    ∃ t : NerveFillers b, coherentNerveTriangleEdge b t = e := by
  let p := SSet.yonedaEquiv.symm e.edge
  have hp : (boundary 1).ι ≫ p = simplicialIntervalCubeBoundaryIso.hom ≫ endpointBoundaryMap b := by
    apply boundary.hom_ext
    intro i
    rw [boundary.ι_ι_assoc]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    fin_cases i
    · exact e.tgt_eq
    · exact e.src_eq
  let g : CubeFillers b := ⟨simplicialIntervalCubeIso.inv ≫ p, by
    apply (cancel_epi simplicialIntervalCubeBoundaryIso.hom).1
    rw [← Category.assoc, simplicialIntervalCubeBoundaryIso_ι, Category.assoc, Iso.hom_inv_id_assoc, hp]⟩
  let t := (fillerEquiv b).symm g
  refine ⟨t, ?_⟩
  apply Edge.ext
  change SSet.yonedaEquiv (simplicialIntervalCubeIso.hom ≫ (endpointFiller b t).val) = e.edge
  have ht : endpointFiller b t = g := (fillerEquiv_apply b t).symm.trans
    ((fillerEquiv b).apply_symm_apply g)
  rw [ht]
  change SSet.yonedaEquiv (simplicialIntervalCubeIso.hom ≫ simplicialIntervalCubeIso.inv ≫ p) = e.edge
  rw [Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]

/-- Every class between the two prescribed long-Hom endpoints is represented
by a triangle with the entire prescribed boundary in the coherent nerve. -/
theorem exists_coherentNerveTriangle_of_class {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) [(endpointHom b).KanComplex]
    (h : SSet.FundamentalGroupoid.mk (coherentNerveTriangleEndpoint b 1) ⟶
      SSet.FundamentalGroupoid.mk (coherentNerveTriangleEndpoint b 0)) :
    ∃ t : NerveFillers b, SSet.FundamentalGroupoid.homMk (coherentNerveTriangleEdge b t) = h := by
  obtain ⟨e, rfl⟩ := fundamentalGroupoid_homMk_surjective h
  obtain ⟨t, ht⟩ := exists_triangle_of_edge b e
  exact ⟨t, congrArg SSet.FundamentalGroupoid.homMk ht⟩

/-- In the canonical model the boundary's long Hom is the enriched Hom
between the images of its literal first and last vertices. -/
theorem coherentRealizationTriangleEndpointHom_eq {C : SSet.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ C) :
    endpointHom (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C))
      (b ≫ topologicalCoherentRealizationAdjunction.unit.app C) =
    (coherentRealizationMappingObject (b.app (op ⦋0⦌) (boundaryPoint 1 0)) ⟶[SSet.{u}]
      coherentRealizationMappingObject (b.app (op ⦋0⦌) (boundaryPoint 1 2))) := by
  let D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)
  let b' : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D :=
    b ≫ topologicalCoherentRealizationAdjunction.unit.app C
  exact congrArg₂ (fun x y : D ↦ x ⟶[SSet.{u}] y)
    (boundaryAdjunct_obj b' 0) (boundaryAdjunct_obj b' (Fin.last 2))


open CartesianMonoidalCategory in
/-- A class with the prescribed endpoints in the canonical mapping Hom has a
coherent-nerve triangle representative. The source has a triangle with the
same prescribed three edges whose image is homotopic to that representative
relative to the full boundary. -/
theorem exists_triangle_with_coherentRealization_representative
    {C : SSet.{u}} [C.Quasicategory] (b : (∂Δ[2] : SSet.{u}) ⟶ C)
    (h : let b' := b ≫ topologicalCoherentRealizationAdjunction.unit.app C
      SSet.FundamentalGroupoid.mk (coherentNerveTriangleEndpoint
        (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)) b' 1) ⟶
      SSet.FundamentalGroupoid.mk (coherentNerveTriangleEndpoint
        (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)) b' 0)) :
    let η := topologicalCoherentRealizationAdjunction.unit.app C
    let b' := b ≫ η
    ∃ (s : (Δ[2] : SSet.{u}) ⟶ C) (_ : (boundary 2).ι ≫ s = b)
        (t : NerveFillers (D := cgSingularEnrichmentFunctor.obj
          (topologicalCoherentRealization.obj C)) b'),
      SSet.FundamentalGroupoid.homMk (coherentNerveTriangleEdge
        (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)) b' t) = h ∧
      ∃ H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ _,
        SSet.ι₀ ≫ H = s ≫ η ∧ SSet.ι₁ ≫ H = t.val ∧
        ((boundary 2).ι ▷ (Δ[1] : SSet.{u})) ≫ H = fst _ _ ≫ b' := by
  let η := topologicalCoherentRealizationAdjunction.unit.app C
  let D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)
  let : ((topologicalCoherentRealization ⋙ topologicalNerveFunctor).obj C).Quasicategory :=
    topologicalNerve_quasicategory _
  let b' : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D := b ≫ η
  let : (endpointHom b').KanComplex := singularEnrichmentHom_kanComplex _ _ _
  obtain ⟨t, ht⟩ := exists_coherentNerveTriangle_of_class b' h
  obtain ⟨s, hs, H, h₀, h₁, hbd⟩ := exists_simplex_filling_boundary_with_coherentHomotopy (C := C)
    (topologicalCoherentRealizationUnit_isCategoricalEquivalence C) b t.val t.prop
  let j : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  refine ⟨s, hs, t, ht, ((Δ[2] : SSet.{u}) ◁ j) ≫ H, ?_, ?_, ?_⟩
  · rw [← Category.assoc]
    exact h₀
  · rw [← Category.assoc]
    exact h₁
  · rw [← whisker_exchange_assoc, hbd, whiskerLeft_fst_assoc]


open CartesianMonoidalCategory in
private theorem prism_comp_face_fst (k : Fin 3) (i : Fin 4) (a : (Δ[2] : SSet.{u}) ⟶ Δ[2])
    (h : ∀ j : Fin 3, (prismWalk k (i.succAbove j)).1 = (SSet.yonedaEquiv a) j) :
    stdSimplex.δ i ≫ prismSimplex k ≫ fst _ Δ[1] = a := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  exact h j

private theorem prism_face_eq (k k' : Fin 3) (i i' : Fin 4)
    (h : ∀ j : Fin 3, prismWalk k (i.succAbove j) = prismWalk k' (i'.succAbove j)) :
    stdSimplex.δ i ≫ prismSimplex.{u} k = stdSimplex.δ i' ≫ prismSimplex k' := by
  apply SSet.yonedaEquiv.injective
  exact prodStdSimplex.objEquiv.injective (OrderHom.ext _ _ (funext h))

private theorem trianglePrism_first : stdSimplex.δ (3 : Fin 4) ≫ prismSimplex.{u} (2 : Fin 3) =
    (SSet.ι₀ : (Δ[2] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[1]) := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply OrderHom.ext
  funext i
  fin_cases i <;> rfl

private theorem trianglePrism_last : stdSimplex.δ (0 : Fin 4) ≫ prismSimplex.{u} (0 : Fin 3) =
    (SSet.ι₁ : (Δ[2] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[1]) := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply OrderHom.ext
  funext i
  fin_cases i <;> rfl

open CartesianMonoidalCategory in
private theorem trianglePrism_side (k : Fin 3) (i : Fin 4)
    (hi : i ≠ k.castSucc) (hi' : i ≠ k.succ) :
    ∃ (j : Fin 3) (l : Fin 2), stdSimplex.δ i ≫ prismSimplex.{u} k ≫ fst _ Δ[1] =
      stdSimplex.σ l ≫ stdSimplex.δ j := by
  fin_cases k <;> fin_cases i
  · exact (hi rfl).elim
  · exact (hi' rfl).elim
  · exact ⟨1, 0, prism_comp_face_fst _ _ _ fun k ↦ by fin_cases k <;> rfl⟩
  · exact ⟨2, 0, prism_comp_face_fst _ _ _ fun k ↦ by fin_cases k <;> rfl⟩
  · exact ⟨0, 0, prism_comp_face_fst _ _ _ fun k ↦ by fin_cases k <;> rfl⟩
  · exact (hi rfl).elim
  · exact (hi' rfl).elim
  · exact ⟨2, 1, prism_comp_face_fst _ _ _ fun k ↦ by fin_cases k <;> rfl⟩
  · exact ⟨0, 1, prism_comp_face_fst _ _ _ fun k ↦ by fin_cases k <;> rfl⟩
  · exact ⟨1, 1, prism_comp_face_fst _ _ _ fun k ↦ by fin_cases k <;> rfl⟩
  · exact (hi rfl).elim
  · exact (hi' rfl).elim

private theorem trianglePrism_degenerate_face {Q : SSet.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ Q) (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Q)
    (hH : ((boundary 2).ι ▷ (Δ[1] : SSet.{u})) ≫ H = fst _ _ ≫ b)
    (k : Fin 3) (i : Fin 4) (j : Fin 3) (l : Fin 2)
    (h : stdSimplex.δ i ≫ prismSimplex.{u} k ≫ fst _ Δ[1] =
      stdSimplex.σ l ≫ stdSimplex.δ j) :
    stdSimplex.δ i ≫ prismSimplex k ≫ H = stdSimplex.σ l ≫ boundary.ι j ≫ b := by
  let a := stdSimplex.δ i ≫ prismSimplex k
  let s := lift (stdSimplex.σ l ≫ boundary.ι j) (a ≫ snd _ (Δ[1] : SSet.{u}))
  have ha : s ≫ ((boundary 2).ι ▷ (Δ[1] : SSet.{u})) = a := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.assoc, boundary.ι_ι]
      exact ((Category.assoc _ _ _).trans h).symm
    · simp [s]
  rw [← Category.assoc, show stdSimplex.δ i ≫ prismSimplex k = a from rfl, ← ha,
    Category.assoc, hH, lift_fst_assoc, Category.assoc]

open CartesianMonoidalCategory in
/-- A prism constant on the triangle boundary gives three tetrahedra joining
its initial and final triangles. Their two other faces are degeneracies of the
prescribed boundary edges. -/
theorem trianglePrism_tetrahedra {Q : SSet.{u}} (b : (∂Δ[2] : SSet.{u}) ⟶ Q)
    (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Q)
    (hH : ((boundary 2).ι ▷ (Δ[1] : SSet.{u})) ≫ H = fst _ _ ≫ b) :
    let T (k : Fin 3) := prismSimplex k ≫ H
    stdSimplex.δ (3 : Fin 4) ≫ T 2 = SSet.ι₀ ≫ H ∧
    stdSimplex.δ (2 : Fin 4) ≫ T 2 = stdSimplex.δ (2 : Fin 4) ≫ T 1 ∧
    stdSimplex.δ (1 : Fin 4) ≫ T 1 = stdSimplex.δ (1 : Fin 4) ≫ T 0 ∧
    stdSimplex.δ (0 : Fin 4) ≫ T 0 = SSet.ι₁ ≫ H ∧
    ∀ (k : Fin 3) (i : Fin 4), i ≠ k.castSucc → i ≠ k.succ →
      ∃ (j : Fin 3) (l : Fin 2),
        stdSimplex.δ i ≫ T k = stdSimplex.σ l ≫ boundary.ι j ≫ b := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, trianglePrism_first]
  · have h := prism_face_eq.{u} 2 1 2 2 (fun j ↦ by fin_cases j <;> rfl)
    rw [← Category.assoc, h, Category.assoc]
  · have h := prism_face_eq.{u} 1 0 1 1 (fun j ↦ by fin_cases j <;> rfl)
    rw [← Category.assoc, h, Category.assoc]
  · rw [← Category.assoc, trianglePrism_last]
  · intro k i hi hi'
    obtain ⟨j, l, h⟩ := trianglePrism_side.{u} k i hi hi'
    exact ⟨j, l, trianglePrism_degenerate_face b H hH k i j l h⟩

end Triangle

section Tetrahedron

open CoherentBoundary RealizedCoherentBoundary CoherentNerveBoundaryFillers

private abbrev boundaryFace {m : ℕ} (i : Fin (m + 2)) :
    cosimplicialThickening.{u}.obj ⦋m⦌ ⟶ coherentRealization.obj (∂Δ[m + 1] : SSet.{u}) :=
  coherentRealizationStdSimplexIso.inv.app ⦋m⦌ ≫ coherentRealization.map (boundary.ι i)

private theorem boundaryFace_obj {m : ℕ} (i : Fin (m + 2)) (j : Fin (m + 1)) :
    (boundaryFace.{u} i).obj (node j) = boundaryVertex m (i.succAbove j) := by
  apply coherentBoundaryToThickening_objects_injective m
  rw [boundaryVertex_label]
  exact congrArg (fun F : cosimplicialThickening.{u}.obj ⦋m⦌ ⟶
    cosimplicialThickening.obj ⦋m + 1⦌ ↦ F.obj (node j)) (face_to_boundary_to_thickening i)

private abbrev tetraFace := boundaryFace.{u} (m := 2)

private theorem tetraFace_obj (i : Fin 4) (j : Fin 3) :
    (tetraFace.{u} i).obj (node j) = boundaryVertex 2 (i.succAbove j) :=
  boundaryFace_obj i j

private def chartHom {m : ℕ} (i j : Fin (m + 2)) :
    (boundaryVertex.{u} m i ⟶[SSet.{u}] boundaryVertex m j) ⟶
      nerve (Path (node i) (node j)) :=
  (coherentBoundaryToThickening m).map _ _ ≫
    eqToHom (congrArg₂ (fun x y : cosimplicialThickening.{u}.obj ⦋m + 1⦌ ↦
      x ⟶[SSet.{u}] y) (boundaryVertex_label m i) (boundaryVertex_label m j))

private def boundaryFaceHom {m : ℕ} (i : Fin (m + 2)) (j k : Fin (m + 1)) :
    nerve (Path (node.{u} j) (node k)) ⟶
      (boundaryVertex.{u} m (i.succAbove j) ⟶[SSet.{u}] boundaryVertex m (i.succAbove k)) :=
  (boundaryFace i).map (node j) (node k) ≫
    eqToHom (congrArg₂ (fun x y : coherentRealization.obj (∂Δ[m + 1] : SSet.{u}) ↦
      x ⟶[SSet.{u}] y) (boundaryFace_obj i j) (boundaryFace_obj i k))

private abbrev faceHom := boundaryFaceHom.{u} (m := 2)

private theorem map_obj_cast {A B : SmallSimplicialCategory.{u}} (F : A ⟶ B)
    {x y x' y' : A} (hx : x = x') (hy : y = y') :
    eqToHom (congrArg₂ (fun a b : A ↦ a ⟶[SSet.{u}] b) hx hy) ≫ F.map x' y' =
      F.map x y ≫ eqToHom (congrArg₂ (fun a b : A ↦ F.obj a ⟶[SSet.{u}] F.obj b) hx hy) := by
  subst x' y'
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem boundaryFaceHom_chart {m : ℕ} (i : Fin (m + 2)) (j k : Fin (m + 1)) :
    boundaryFaceHom.{u} i j k ≫ chartHom  (i.succAbove j) (i.succAbove k) =
      nerveMap (SimplicialThickening.functorMap (SimplexCategory.δ i).toOrderHom.uliftMap
        (node.{u} j) (node k)) := by
  unfold boundaryFaceHom chartHom
  rw [Category.assoc, ← Category.assoc (eqToHom _) ((coherentBoundaryToThickening m).map _ _),
    map_obj_cast _ (boundaryFace_obj i j) (boundaryFace_obj i k)]
  simp only [Category.assoc, eqToHom_trans]
  rw [← Category.assoc]
  exact RealizedCoherentBoundary.map_eq_of_eq (face_to_boundary_to_thickening i) (node j) (node k)

private theorem faceHom_chart (i : Fin 4) (j k : Fin 3) :
    faceHom.{u} i j k ≫ chartHom (i.succAbove j) (i.succAbove k) =
      nerveMap (SimplicialThickening.functorMap (SimplexCategory.δ i).toOrderHom.uliftMap
        (node.{u} j) (node k)) :=
  boundaryFaceHom_chart i j k

private theorem chartHom_comp {m : ℕ} {i j k : Fin (m + 2)} {A : SSet.{u}}
    (f : A ⟶ (boundaryVertex.{u} m i ⟶[SSet.{u}] boundaryVertex m j))
    (g : A ⟶ (boundaryVertex.{u} m j ⟶[SSet.{u}] boundaryVertex m k)) :
    lift f g ≫ eComp SSet.{u} _ _ _ ≫ chartHom i k =
      lift (f ≫ chartHom i j) (g ≫ chartHom j k) ≫
        eComp SSet.{u} (node i) (node j) (node k) := by
  have h {x y z x' y' z' : cosimplicialThickening.{u}.obj ⦋m + 1⦌}
      (hx : x = x') (hy : y = y') (hz : z = z')
      (f' : A ⟶ (x ⟶[SSet.{u}] y)) (g' : A ⟶ (y ⟶[SSet.{u}] z)) :
      (lift f' g' ≫ eComp SSet.{u} x y z) ≫
        eqToHom (congrArg₂ (fun x y : cosimplicialThickening.{u}.obj ⦋m + 1⦌ ↦ x ⟶[SSet.{u}] y) hx hz) =
      lift (f' ≫ eqToHom (congrArg₂ (fun x y : cosimplicialThickening.{u}.obj ⦋m + 1⦌ ↦ x ⟶[SSet.{u}] y) hx hy))
        (g' ≫ eqToHom (congrArg₂ (fun x y : cosimplicialThickening.{u}.obj ⦋m + 1⦌ ↦ x ⟶[SSet.{u}] y) hy hz)) ≫
        eComp SSet.{u} x' y' z' := by
    subst x' y' z'
    simp
  unfold chartHom
  rw [← Category.assoc (eComp _ _ _ _) _ _, (coherentBoundaryToThickening m).map_comp,
    ← Category.assoc, ← Category.assoc, lift_map]
  rw [← Category.assoc]
  simpa only [Category.assoc] using! h (boundaryVertex_label m i) (boundaryVertex_label m j) (boundaryVertex_label m k) _ _

private theorem chartHom_endpoint (m : ℕ) :
    chartHom.{u} (m := m) 0 (Fin.last (m + 1)) ≫ (endpointCubeIso m).hom =
      (boundaryHomIso m).hom ≫ (simplicialCubeBoundary m).ι := by
  rw [boundaryHomIso_ι]
  simp only [chartHom, simplexHomIso, Iso.trans_hom, asIso_hom]
  rfl

private def squareCoordinates : ULift.{u} (Fin 2 × Fin 2) ≃o Set (ULift.{u} (Fin 2)) := by
  classical
  refine
    { toFun := fun p ↦ {i | (if i.down = 0 then p.down.1 else p.down.2) = 1}
      invFun := fun S ↦ ULift.up (if ULift.up 0 ∈ S then 1 else 0, if ULift.up 1 ∈ S then 1 else 0)
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }
  · rintro ⟨a,b⟩
    apply ULift.ext
    simp only [Set.mem_ofPred_eq]
    fin_cases a <;> fin_cases b <;> simp
  · intro S
    ext ⟨i⟩
    fin_cases i
    · change (if ULift.up 0 ∈ S then (1 : Fin 2) else 0) = 1 ↔ ULift.up 0 ∈ S
      split <;> simp_all
    · change (if ULift.up 1 ∈ S then (1 : Fin 2) else 0) = 1 ↔ ULift.up 1 ∈ S
      split <;> simp_all
  · rintro ⟨a,b⟩ ⟨c,d⟩
    change (∀ i : ULift.{u} (Fin 2), (if i.down = 0 then a else b) = 1 →
      (if i.down = 0 then c else d) = 1) ↔ (a ≤ c ∧ b ≤ d)
    have h (x y : Fin 2) : (x = 1 → y = 1) ↔ x ≤ y := by
      fin_cases x <;> fin_cases y <;> decide
    rw [← h a c, ← h b d]
    constructor
    · exact fun hs ↦ ⟨hs (ULift.up 0), hs (ULift.up 1)⟩
    · rintro ⟨ha, hb⟩ ⟨i⟩
      fin_cases i
      · exact ha
      · exact hb

private def squareCubeIso : (Δ[1] : SSet.{u}) ⊗ Δ[1] ≅ simplicialCube 2 :=
  prodStdSimplex.isoNerve 1 1 ≪≫ nerveFunctor.mapIso
    (Cat.isoOfEquiv (C := Cat.of (ULift.{u} (Fin 2 × Fin 2)))
      (D := Cat.of (Set (ULift.{u} (Fin 2)))) squareCoordinates.equivalence
      squareCoordinates.symm_apply_apply squareCoordinates.apply_symm_apply
      (fun p ↦ by
        change (_ : p ⟶ squareCoordinates.symm (squareCoordinates p)) = _
        exact ULift.ext (Subsingleton.elim _ _))
      (fun p ↦ by
        change (_ : squareCoordinates (squareCoordinates.symm p) ⟶ p) = _
        exact Subsingleton.elim _ _))

private def squareSide (i j : Fin 2) : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  if i = 0 then leftCylinderEndpoint j Δ[1] else
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j))

private theorem squareSide_app (i j : Fin 2) {q : SimplexCategoryᵒᵖ}
    (z : (Δ[1] : SSet.{u}).obj q) :
    (squareSide i j).app q z =
      if i = 0 then (SSet.const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm j) |>.app q z, z)
      else (z, SSet.const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm j) |>.app q z) := by
  fin_cases i <;> rfl

private theorem squareCubeIso_mem {n : ℕ} (z : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋n⦌)
    (i : Fin 2) (k : Fin (n + 1)) :
    ULift.up i ∈ (squareCubeIso.hom.app _ z).obj k ↔
      (if i = 0 then z.1 k else z.2 k) = 1 := Iff.rfl

private theorem range_squareSide_le (i j : Fin 2) :
    Subcomplex.range (squareSide i j ≫ squareCubeIso.{u}.hom) ≤ simplicialCubeBoundary 2 := by
  rintro ⟨⟨n⟩⟩ _ ⟨z, rfl⟩
  have h (k : Fin (n + 1)) :
      ULift.up i ∈ (squareCubeIso.hom.app _ ((squareSide i j).app _ z)).obj k ↔ j = 1 := by
    rw [squareCubeIso_mem, squareSide_app]
    fin_cases i <;> rfl
  fin_cases j
  · apply (le_sup_of_le_right (le_iSup simplicialCubeLowerFace i)) (i := op ⦋n⦌)
    exact fun hm ↦ by simpa using (h (Fin.last n)).mp hm
  · apply (le_sup_of_le_left (le_iSup simplicialCubeUpperFace i)) (i := op ⦋n⦌)
    exact (h 0).mpr rfl

/-- A side of the endpoint square, with coordinate `i` fixed at `j`. -/
@[no_expose] def endpointSquareSide (i j : Fin 2) : (Δ[1] : SSet.{u}) ⟶ (simplicialCubeBoundary 2 : SSet.{u}) :=
  Subcomplex.lift (squareSide i j ≫ squareCubeIso.hom) (range_squareSide_le i j)

private theorem endpointSquareSide_ι (i j : Fin 2) :
    endpointSquareSide.{u} i j ≫ (simplicialCubeBoundary 2).ι =
      squareSide i j ≫ squareCubeIso.hom :=
  Subcomplex.lift_ι _ _

private theorem squareSide_cover {q : SimplexCategoryᵒᵖ}
    (z : (simplicialCubeBoundary.{u} 2 : SSet).obj q) :
    ∃ (i j : Fin 2) (x : (Δ[1] : SSet.{u}).obj q), (endpointSquareSide i j).app q x = z := by
  obtain ⟨⟨n⟩⟩ := q
  let w := squareCubeIso.inv.app (op ⦋n⦌) z.val
  have hw : squareCubeIso.hom.app (op ⦋n⦌) w = z.val :=
    ConcreteCategory.congr_hom (NatTrans.congr_app squareCubeIso.inv_hom_id _) _
  have hz := z.prop
  simp only [simplicialCubeBoundary, Subfunctor.max_obj, Subfunctor.iSup_obj, Set.mem_union,
    Set.mem_iUnion] at hz
  have H (i j : Fin 2) (h : ∀ k, (if i = 0 then w.1 k else w.2 k) = j) :
      ∃ x : (Δ[1] : SSet.{u}) _⦋n⦌, (endpointSquareSide i j).app _ x = z := by
    refine ⟨if i = 0 then w.2 else w.1, Subtype.ext ?_⟩
    change squareCubeIso.hom.app _ ((squareSide i j).app _ _) = z.val
    rw [← hw, squareSide_app]
    congr 1
    fin_cases i
    · exact Prod.ext (stdSimplex.ext _ _ fun k ↦ (h k).symm) rfl
    · exact Prod.ext rfl (stdSimplex.ext _ _ fun k ↦ (h k).symm)
  rcases hz with ⟨i, hi⟩ | ⟨i, hi⟩
  · refine ⟨i, 1, H i 1 fun k ↦ ?_⟩
    apply (squareCubeIso_mem w i k).mp
    rw [hw]
    exact leOfHom (z.val.map (homOfLE (Fin.zero_le k))) hi
  · refine ⟨i, 0, H i 0 fun k ↦ ?_⟩
    have hne : (if i = 0 then w.1 k else w.2 k) ≠ 1 := by
      intro he
      have hm := (squareCubeIso_mem w i k).mpr he
      rw [hw] at hm
      exact hi (leOfHom (z.val.map (homOfLE (Fin.le_last k))) hm)
    generalize he : (if i = 0 then w.1 k else w.2 k) = b at *
    fin_cases b
    · rfl
    · exact (hne rfl).elim

private theorem hom_ext_of_cover {I : Type} {A X M : SSet.{u}}
    (side : I → (A ⟶ X))
    (cover : ∀ (q : SimplexCategoryᵒᵖ) (z : X.obj q), ∃ i x, (side i).app q x = z)
    {f g : X ⟶ M} (h : ∀ i, side i ≫ f = side i ≫ g) : f = g := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨i, x, hx⟩ := cover q z
  have h' : f.app q ((side i).app q x) = g.app q ((side i).app q x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (h i) q) x
  exact (congrArg (f.app q) hx.symm).trans (h'.trans (congrArg (g.app q) hx))

private theorem endpointSquareSide_hom_ext {M : SSet.{u}}
    {f g : (simplicialCubeBoundary 2 : SSet.{u}) ⟶ M}
    (h : ∀ i j, endpointSquareSide i j ≫ f = endpointSquareSide i j ≫ g) : f = g :=
  hom_ext_of_cover (fun p : Fin 2 × Fin 2 ↦ endpointSquareSide p.1 p.2)
    (fun _ z ↦ by
      obtain ⟨i, j, x, hx⟩ := squareSide_cover z
      exact ⟨(i, j), x, hx⟩)
    (fun p ↦ h p.1 p.2)

open LeanFormalizations.Quasicategories.SimplicialSquareGluing in
private theorem square_commutes_aux {M : SSet.{u}}
    {a b c d : M _⦋0⦌} (f : Edge a b) (g : Edge b d) (h : Edge a c) (k : Edge c d)
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ M)
    (hf : SSet.ι₀ ≫ s = SSet.yonedaEquiv.symm f.edge)
    (hg : leftCylinderEndpoint 1 Δ[1] ≫ s = SSet.yonedaEquiv.symm g.edge)
    (hh : leftCylinderEndpoint 0 Δ[1] ≫ s = SSet.yonedaEquiv.symm h.edge)
    (hk : SSet.ι₁ ≫ s = SSet.yonedaEquiv.symm k.edge) :
    (FundamentalGroupoid.homMk f ≫ FundamentalGroupoid.homMk g =
      FundamentalGroupoid.homMk h ≫ FundamentalGroupoid.homMk k) ∧
    (HomotopyCategory.homMk f ≫ HomotopyCategory.homMk g =
      HomotopyCategory.homMk h ≫ HomotopyCategory.homMk k)
:= by
  let t := SSet.yonedaEquiv (triangle10 ≫ s)
  let t' := SSet.yonedaEquiv (triangle01 ≫ s)
  have δ10₂ : stdSimplex.δ 2 ≫ triangle10.{u} = SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [triangle10, Category.assoc, lift_fst, lift_snd, ι₀_fst, ι₀_snd] <;> decide
  have δ10₀ : stdSimplex.δ 0 ≫ triangle10.{u} = leftCylinderEndpoint 1 Δ[1] := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [triangle10, leftCylinderEndpoint, Category.assoc, lift_fst, lift_snd] <;> decide
  have δ01₂ : stdSimplex.δ 2 ≫ triangle01.{u} = leftCylinderEndpoint 0 Δ[1] := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [triangle01, leftCylinderEndpoint, Category.assoc, lift_fst, lift_snd] <;> decide
  have δ01₀ : stdSimplex.δ 0 ≫ triangle01.{u} = SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [triangle01, Category.assoc, lift_fst, lift_snd, ι₁_fst, ι₁_snd] <;> decide
  have face {i : Fin 3} {v : (Δ[2] : SSet.{u}) ⟶ M} {e : M _⦋1⦌}
      (he : stdSimplex.δ i ≫ v = SSet.yonedaEquiv.symm e) :
      M.δ i (SSet.yonedaEquiv v) = e := by
    apply SSet.yonedaEquiv.symm.injective
    rwa [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
  have h₂ : M.δ 2 t = f.edge := face (by rw [← Category.assoc, δ10₂, hf])
  have h₀ : M.δ 0 t = g.edge := face (by rw [← Category.assoc, δ10₀, hg])
  let e : Edge a d := Edge.mk (M.δ 1 t)
    (by rw [show M.δ 1 (M.δ 1 t) = M.δ 1 (M.δ 2 t) from by
              exact (SSet.δ_comp_δ_apply (by decide : (1 : Fin 2) ≤ (1 : Fin 2)) t).symm,
            h₂, f.src_eq])
    (by rw [show M.δ 0 (M.δ 1 t) = M.δ 0 (M.δ 0 t) from by
              exact SSet.δ_comp_δ_apply (by decide : (0 : Fin 2) ≤ (0 : Fin 2)) t,
            h₀, g.tgt_eq])
  have h₁' : M.δ 1 t' = e.edge := by
    apply SSet.yonedaEquiv.symm.injective
    dsimp [t, t', e]
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← Category.assoc, ← Category.assoc,
      δ₁_triangle10, δ₁_triangle01]
  constructor
  · exact (Edge.CompStruct.mk (e₀₁ := f) (e₁₂ := g) (e₀₂ := e) t h₂ h₀ rfl).homMk_comp.trans
      (Edge.CompStruct.mk (e₀₁ := h) (e₁₂ := k) (e₀₂ := e) t'
        (face (by rw [← Category.assoc, δ01₂, hh]))
        (face (by rw [← Category.assoc, δ01₀, hk])) h₁').homMk_comp.symm
  · exact (HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (e₀₁ := f) (e₁₂ := g) (e₀₂ := e) t h₂ h₀ rfl)).trans
      (HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.mk (e₀₁ := h) (e₁₂ := k) (e₀₂ := e) t'
          (face (by rw [← Category.assoc, δ01₂, hh]))
          (face (by rw [← Category.assoc, δ01₀, hk])) h₁')).symm

private theorem square_commutes {M : SSet.{u}}
    {a b c d : M _⦋0⦌} (f : Edge a b) (g : Edge b d) (h : Edge a c) (k : Edge c d)
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ M)
    (hf : SSet.ι₀ ≫ s = SSet.yonedaEquiv.symm f.edge)
    (hg : leftCylinderEndpoint 1 Δ[1] ≫ s = SSet.yonedaEquiv.symm g.edge)
    (hh : leftCylinderEndpoint 0 Δ[1] ≫ s = SSet.yonedaEquiv.symm h.edge)
    (hk : SSet.ι₁ ≫ s = SSet.yonedaEquiv.symm k.edge) :
    FundamentalGroupoid.homMk f ≫ FundamentalGroupoid.homMk g =
      FundamentalGroupoid.homMk h ≫ FundamentalGroupoid.homMk k :=
  (square_commutes_aux f g h k s hf hg hh hk).1

private theorem square_commutes_homotopyCategory {M : SSet.{u}}
    {a b c d : M _⦋0⦌} (f : Edge a b) (g : Edge b d) (h : Edge a c) (k : Edge c d)
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ M)
    (hf : SSet.ι₀ ≫ s = SSet.yonedaEquiv.symm f.edge)
    (hg : leftCylinderEndpoint 1 Δ[1] ≫ s = SSet.yonedaEquiv.symm g.edge)
    (hh : leftCylinderEndpoint 0 Δ[1] ≫ s = SSet.yonedaEquiv.symm h.edge)
    (hk : SSet.ι₁ ≫ s = SSet.yonedaEquiv.symm k.edge) :
    HomotopyCategory.homMk f ≫ HomotopyCategory.homMk g =
      HomotopyCategory.homMk h ≫ HomotopyCategory.homMk k :=
  (square_commutes_aux f g h k s hf hg hh hk).2
private def trianglePath : (Δ[1] : SSet.{u}) ⟶ nerve (Path (node (0 : Fin 3)) (node 2)) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁
    (fromEndpoint (by decide) (spine (0 : Fin 3) 1 2 (by decide) (by decide))))

private def edgePath {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j) :
    (Δ[1] : SSet.{u}) ⟶ nerve (Path (node.{u} i) (node j)) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (𝟙 (endpoint i j h)))

private abbrev tetraHom (i j : Fin 4) :=
  boundaryVertex.{u} 2 i ⟶[SSet.{u}] boundaryVertex 2 j

private def boundaryComp {i j k : Fin 4} (f : (Δ[1] : SSet.{u}) ⟶ tetraHom i j)
    (g : (Δ[1] : SSet.{u}) ⟶ tetraHom j k) : (Δ[1] : SSet.{u}) ⟶ tetraHom i k :=
  lift f g ≫ eComp SSet.{u} (boundaryVertex 2 i) (boundaryVertex 2 j) (boundaryVertex 2 k)

private def actualTetraSide (i j : Fin 2) : (Δ[1] : SSet.{u}) ⟶ tetraHom 0 3 :=
  if i = 0 then
    if j = 0 then trianglePath ≫ faceHom 1 0 2
    else boundaryComp (i := 0) (j := 1) (k := 3)
      (edgePath 0 1 (by decide) ≫ faceHom 3 0 1) (trianglePath ≫ faceHom 0 0 2)
  else
    if j = 0 then trianglePath ≫ faceHom 2 0 2
    else boundaryComp (i := 0) (j := 2) (k := 3)
      (trianglePath ≫ faceHom 3 0 2) (edgePath 1 2 (by decide) ≫ faceHom 0 1 2)

private abbrev facePath (i : Fin 4) (j k : Fin 3)
    (f : (Δ[1] : SSet.{u}) ⟶ nerve (Path (node j) (node k))) :=
  f ≫ nerveMap (SimplicialThickening.functorMap (SimplexCategory.δ i).toOrderHom.uliftMap
    (node.{u} j) (node k))

private theorem facePath_eq (i : Fin 4) (j k : Fin 3)
    (f : (Δ[1] : SSet.{u}) ⟶ nerve (Path (node j) (node k))) :
    (f ≫ faceHom i j k) ≫ chartHom (i.succAbove j) (i.succAbove k) = facePath i j k f := by
  rw [Category.assoc, faceHom_chart]
  rfl

private def chartTetraSide (i j : Fin 2) : (Δ[1] : SSet.{u}) ⟶
    nerve (Path (node (0 : Fin 4)) (node 3)) :=
  if i = 0 then
    if j = 0 then facePath 1 0 2 trianglePath
    else lift (facePath 3 0 1 (edgePath 0 1 (by decide))) (facePath 0 0 2 trianglePath) ≫
      eComp SSet.{u} (node (0 : Fin 4)) (node 1) (node 3)
  else
    if j = 0 then facePath 2 0 2 trianglePath
    else lift (facePath 3 0 2 trianglePath) (facePath 0 1 2 (edgePath 1 2 (by decide))) ≫
      eComp SSet.{u} (node (0 : Fin 4)) (node 2) (node 3)

private theorem actualTetraSide_chartHom (i j : Fin 2) :
    actualTetraSide.{u} i j ≫ chartHom 0 3 = chartTetraSide i j := by
  fin_cases i <;> fin_cases j
  · exact facePath_eq 1 0 2 trianglePath
  · change boundaryComp _ _ ≫ _ = _
    rw [boundaryComp, Category.assoc, chartHom_comp]
    exact congrArg₂ (fun p q ↦ lift p q ≫ eComp SSet.{u} (node (0 : Fin 4)) (node 1) (node 3))
      (facePath_eq 3 0 1 (edgePath 0 1 (by decide))) (facePath_eq 0 0 2 trianglePath)
  · exact facePath_eq 2 0 2 trianglePath
  · change boundaryComp _ _ ≫ _ = _
    rw [boundaryComp, Category.assoc, chartHom_comp]
    exact congrArg₂ (fun p q ↦ lift p q ≫ eComp SSet.{u} (node (0 : Fin 4)) (node 2) (node 3))
      (facePath_eq 3 0 2 trianglePath) (facePath_eq 0 1 2 (edgePath 1 2 (by decide)))

private theorem yoneda_comp_obj {n : ℕ} {i j k : Fin (n + 1)}
    (f : (Δ[1] : SSet.{u}) ⟶ nerve (Path (node i) (node j)))
    (g : (Δ[1] : SSet.{u}) ⟶ nerve (Path (node j) (node k))) (t : Fin 2) :
    (SSet.yonedaEquiv (lift f g ≫ eComp SSet.{u} (node i) (node j) (node k))).obj t =
      (SSet.yonedaEquiv f).obj t ≫ (SSet.yonedaEquiv g).obj t := rfl

private theorem facePath_set (i : Fin 4) (j k : Fin 3)
    (f : (Δ[1] : SSet.{u}) ⟶ nerve (Path (node j) (node k))) (t : Fin 2) :
    ((SSet.yonedaEquiv (facePath i j k f)).obj t).I =
      (SimplexCategory.δ i).toOrderHom.uliftMap '' ((SSet.yonedaEquiv f).obj t).I := rfl

private theorem trianglePath_set (t : Fin 2) :
    ((SSet.yonedaEquiv trianglePath.{u}).obj t).I =
      if t = 0 then {ULift.up 0, ULift.up 2} else {ULift.up 0, ULift.up 1, ULift.up 2} := by
  unfold trianglePath
  erw [Equiv.apply_symm_apply]
  fin_cases t
  · rfl
  · change (({ULift.up 0, ULift.up 1} : Set (ULift.{u} (Fin 3))) ∪
      {ULift.up 1, ULift.up 2}) = {ULift.up 0, ULift.up 1, ULift.up 2}
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

private theorem edgePath_set {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j) (t : Fin 2) :
    ((SSet.yonedaEquiv (edgePath.{u} i j h)).obj t).I = {ULift.up i, ULift.up j} := by
  unfold edgePath
  erw [Equiv.apply_symm_apply]
  fin_cases t <;> rfl

set_option maxHeartbeats 600000 in
private theorem actualTetraSide_chart (i j : Fin 2) :
    actualTetraSide.{u} i j ≫ chartHom 0 3 ≫ (endpointCubeIso 2).hom =
      squareSide i j ≫ squareCubeIso.hom := by
  rw [← Category.assoc, actualTetraSide_chartHom]
  apply SSet.yonedaEquiv.injective
  apply nerve.ext_of_isThin
  funext t
  ext ⟨k⟩
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, endpointCubeIso_app_mem, squareCubeIso_mem]
  have hs : SSet.yonedaEquiv (squareSide.{u} i j) =
      (squareSide i j).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := rfl
  rw [hs, squareSide_app]
  have comp_set {n : ℕ} {a b c : Thick.{u} n} (p : Path a b) (q : Path b c) :
      (p ≫ q).I = p.I ∪ q.I := rfl
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases t
  all_goals
    simp [chartTetraSide, CoherentBoundary.interiorVertex]
    try erw [yoneda_comp_obj, comp_set]
    repeat' erw [facePath_set]
    repeat' erw [trianglePath_set]
    try erw [edgePath_set]
    simp only [ite_true, ite_false, show (1 : Fin 2) ≠ 0 by decide,
      Set.image_insert_eq, Set.image_singleton, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    decide

private theorem actualTetraSide_boundaryHomIso (i j : Fin 2) :
    actualTetraSide.{u} i j ≫ (boundaryHomIso 2).hom = endpointSquareSide i j := by
  apply (cancel_mono (simplicialCubeBoundary 2).ι).mp
  rw [Category.assoc, ← chartHom_endpoint, endpointSquareSide_ι]
  exact actualTetraSide_chart i j

set_option backward.isDefEq.respectTransparency false in
private theorem boundaryFace_action {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (b : (∂Δ[n + 2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin (n + 3)) :
    boundaryFace i ≫ boundaryAdjunct b = SSet.yonedaEquiv (boundary.ι i ≫ b) := by
  let G := boundaryAdjunct b
  let F := SSet.yonedaEquiv (boundary.ι i ≫ b)
  let e := coherentRealizationStdSimplexIso.{u}.app ⦋n + 1⦌
  apply (cancel_epi e.hom).mp
  have he : coherentRealizationAdjunction.homEquiv _ _ e.hom = SSet.yonedaEquiv.symm
      (𝟙 (cosimplicialThickening.{u}.obj ⦋n + 1⦌)) := ordinal_adjunct n
  change e.hom ≫ (e.inv ≫ coherentRealization.map (boundary.ι i)) ≫ G = e.hom ≫ F
  rw [← Category.assoc e.hom, Iso.hom_inv_id_assoc]
  apply (coherentRealizationAdjunction.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_right, he]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact (Category.id_comp F).symm

private theorem tetraFace_action {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4) :
    tetraFace i ≫ boundaryAdjunct b = SSet.yonedaEquiv (boundary.ι i ≫ b) :=
  boundaryFace_action b i

/-- The long Hom path used for a 2-simplex of a coherent nerve. It travels
from the direct edge to the enriched composite of the other two edges. -/
@[no_expose] def coherentNerveTrianglePath {D : SmallSimplicialCategory.{u}}
    (t : (Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    (Δ[1] : SSet.{u}) ⟶
      ((SSet.yonedaEquiv t).obj ⟨ULift.up 0⟩ ⟶[SSet.{u}]
        (SSet.yonedaEquiv t).obj ⟨ULift.up 2⟩) :=
  trianglePath ≫ (SSet.yonedaEquiv t).map (node 0) (node 2)

set_option backward.isDefEq.respectTransparency false in
/-- A degenerate triangular face contributes a constant long-Hom path. -/
theorem coherentNerveTrianglePath_degenerate {D : SmallSimplicialCategory.{u}}
    (t : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 2) :
    ∃ a, coherentNerveTrianglePath (stdSimplex.σ i ≫ t) = SSet.const a := by
  let F : cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ D := SSet.yonedaEquiv t
  let G := cosimplicialThickening.{u}.map (SimplexCategory.σ i)
  have h : (SSet.yonedaEquiv (stdSimplex.σ i ≫ t) :
      cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ D) = G ≫ F :=
    (SSet.yonedaEquiv_naturality (SimplexCategory.σ i) t).symm
  unfold coherentNerveTrianglePath
  rw [h]
  let p := trianglePath ≫ G.map (node 0) (node 2)
  let a := p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have : Subsingleton (Path (G.obj (node 0)) (G.obj (node 2))) :=
    SimplicialThickening.Path.subsingleton_of_forall_not_lt fun ⟨k⟩ hk h' ↦
      (show ∀ x y z : Fin 2, x < y → ¬ y < z by decide) _ k _ hk h'
  have hp : p = SSet.const a := SimplicialThickening.hom_ext_of_subsingleton _ _
  refine ⟨(F.map _ _).app (op ⦋0⦌) a, ?_⟩
  change p ≫ F.map _ _ = _
  rw [hp, SSet.const_comp]

private theorem trianglePath_cube : trianglePath.{u} ≫ (endpointCubeIso 1).hom =
    simplicialIntervalCubeIso.hom := by
  apply SSet.yonedaEquiv.injective
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  ext j
  obtain rfl : j = ULift.up (0 : Fin 1) := Subsingleton.elim ..
  rw [SSet.yonedaEquiv_comp, endpointCubeIso_app_mem, trianglePath_set]
  change _ ↔ ULift.up (0 : Fin 1) ∈ (simplicialIntervalCubeIso.hom.app _
    (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).obj i
  rw [simplicialIntervalCubeIso_app_mem]
  have hi : (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) i = i := rfl
  rw [hi]
  fin_cases i <;> simp [interiorVertex]

set_option backward.isDefEq.respectTransparency false in
/-- The interval used to extract the class of a boundary filler is the long
Hom path of its actual simplex, transported to the boundary's endpoint Hom. -/
theorem coherentNerveTriangleEdge_path {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (t : NerveFillers b) :
    ∃ h : ((SSet.yonedaEquiv t.val).obj ⟨ULift.up 0⟩ ⟶[SSet.{u}]
        (SSet.yonedaEquiv t.val).obj ⟨ULift.up 2⟩) = endpointHom b,
      SSet.yonedaEquiv.symm (coherentNerveTriangleEdge b t).edge =
        coherentNerveTrianglePath t.val ≫ eqToHom h := by
  let e := coherentRealizationStdSimplexIso.{u}.app ⦋2⦌
  let F := (coherentRealizationAdjunction.homEquiv _ _).symm t.val
  let G := e.inv ≫ F
  have hModel := restrict_to_model (adjunct_restrict b t)
  have hAdj : e.hom ≫ G = F := e.hom_inv_id_assoc F
  have hYoneda : G = SSet.yonedaEquiv t.val := by
    apply (cancel_epi e.hom).1
    rw [hAdj]
    apply (coherentRealizationAdjunction.homEquiv _ _).injective
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right, ordinal_adjunct 1]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (Category.id_comp (SSet.yonedaEquiv t.val : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ D)).symm
  have hNormalize : (⟨e.hom ≫ G, restrict_of_model hModel⟩ :
      RealizationFillers (boundaryAdjunct b)) = adjunctEquiv b t := Subtype.ext hAdj
  have hEndpoint := realizationEndpointMap_model b hModel
  rw [hNormalize] at hEndpoint
  change (endpointFiller b t).val = _ at hEndpoint
  have objEq (x : cosimplicialThickening.{u}.obj ⦋2⦌) :
      G.obj x = (SSet.yonedaEquiv t.val).obj x := congrArg (fun f ↦ f.obj x) hYoneda
  let k := congrArg₂ (fun x y : D ↦ x ⟶[SSet.{u}] y) (objEq (node 0)) (objEq (node 2))
  let l := congrArg (fun T : pathModel.{u} 1 ⟶ D ↦ T.obj ⟨⊥⟩ ⟶[SSet.{u}] T.obj ⟨⊤⟩) hModel
  refine ⟨k.symm.trans l, ?_⟩
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (simplicialIntervalCubeIso.hom ≫ (endpointFiller b t).val)) = _
  rw [Equiv.symm_apply_apply, hEndpoint, ← trianglePath_cube, Category.assoc, Iso.hom_inv_id_assoc]
  have hm := RealizedCoherentBoundary.map_eq_of_eq hYoneda (node 0) (node 2)
  change G.map (node 0) (node 2) ≫ eqToHom k = _ at hm
  have hm' : G.map (node 0) (node 2) =
      (SSet.yonedaEquiv t.val).map (node 0) (node 2) ≫ eqToHom k.symm := by
    rw [← hm, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  change trianglePath ≫ G.map (node 0) (node 2) ≫ eqToHom l =
    (trianglePath ≫ (SSet.yonedaEquiv t.val).map (node 0) (node 2)) ≫ eqToHom (k.symm.trans l)
  simp only [hm', Category.assoc, eqToHom_trans]

private theorem faceHom_action {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4) (j k : Fin 3) :
    let F := SSet.yonedaEquiv (boundary.ι i ≫ b)
    let G := boundaryAdjunct b
    let h (l : Fin 3) : F.obj (node l) = G.obj (boundaryVertex 2 (i.succAbove l)) :=
      (congrArg (fun E : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ D ↦ E.obj (node l))
        (tetraFace_action b i)).symm.trans (congrArg G.obj (tetraFace_obj i l))
    faceHom i j k ≫ G.map _ _ =
      F.map (node j) (node k) ≫ eqToHom (congrArg₂ (fun x y : D ↦ x ⟶[SSet.{u}] y) (h j) (h k)) := by
  dsimp only [faceHom]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((tetraFace i).map _ _ ≫ ·)
    (map_obj_cast _ (tetraFace_obj i j) (tetraFace_obj i k))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  have hh := RealizedCoherentBoundary.map_eq_of_eq (tetraFace_action b i).symm (node j) (node k)
  exact (congrArg (· ≫ _) hh.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _)))

private def realizedTetrahedronSide {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i j : Fin 2) :
    (Δ[1] : SSet.{u}) ⟶ endpointHom b :=
  actualTetraSide i j ≫ (boundaryAdjunct b).map _ _

private theorem realizedTetrahedronSide_eq {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i j : Fin 2) :
    realizedTetrahedronSide b i j = endpointSquareSide i j ≫ endpointBoundaryMap b := by
  rw [← actualTetraSide_boundaryHomIso, realizedTetrahedronSide, endpointBoundaryMap,
    Category.assoc, Iso.hom_inv_id_assoc]
  rfl

abbrev tetraVertex {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (j : Fin 4) :=
  (boundaryAdjunct B).obj (boundaryVertex 2 j)

private theorem tetraFaceObjEq {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4) (l : Fin 3) :
    (SSet.yonedaEquiv (boundary.ι i ≫ B)).obj (node l) = tetraVertex B (i.succAbove l) :=
  (congrArg (fun E : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ D ↦ E.obj (node l))
    (tetraFace_action B i)).symm.trans (congrArg (boundaryAdjunct B).obj (tetraFace_obj i l))

private def tetraFaceMap {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4) (j k : Fin 3) :
    nerve (Path (node.{u} j) (node k)) ⟶
      (tetraVertex B (i.succAbove j) ⟶[SSet.{u}] tetraVertex B (i.succAbove k)) :=
  (SSet.yonedaEquiv (boundary.ι i ≫ B)).map (node j) (node k) ≫
    eqToHom (congrArg₂ (fun x y : D ↦ x ⟶[SSet.{u}] y) (tetraFaceObjEq B i j) (tetraFaceObjEq B i k))

private theorem faceHom_action' {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4) (j k : Fin 3) :
    faceHom i j k ≫ (boundaryAdjunct B).map _ _ = tetraFaceMap B i j k :=
  faceHom_action B i j k

/-- The sides of the endpoint square, with coordinate `i` fixed at `j`.
The sides `(1, 0)` and `(0, 0)` come from faces 2 and 1. The side
`(0, 1)` is face 0 precomposed with edge 01, and the side `(1, 1)`
is face 3 postcomposed with edge 23. -/
@[no_expose] def coherentNerveTetrahedronSide {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i j : Fin 2) :
    (Δ[1] : SSet.{u}) ⟶ endpointHom B :=
  if i = 0 then
    if j = 0 then trianglePath ≫ tetraFaceMap B 1 0 2
    else lift (edgePath 0 1 (by decide) ≫ tetraFaceMap B 3 0 1)
        (trianglePath ≫ tetraFaceMap B 0 0 2) ≫
      eComp SSet.{u} (tetraVertex B 0) (tetraVertex B 1) (tetraVertex B 3)
  else
    if j = 0 then trianglePath ≫ tetraFaceMap B 2 0 2
    else lift (trianglePath ≫ tetraFaceMap B 3 0 2)
        (edgePath 1 2 (by decide) ≫ tetraFaceMap B 0 1 2) ≫
      eComp SSet.{u} (tetraVertex B 0) (tetraVertex B 2) (tetraVertex B 3)

set_option backward.isDefEq.respectTransparency false in
private theorem realizedTetrahedronSide_faces {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i j : Fin 2) :
    realizedTetrahedronSide B i j = coherentNerveTetrahedronSide B i j := by
  unfold realizedTetrahedronSide coherentNerveTetrahedronSide actualTetraSide
  split <;> split
  · exact Category.assoc _ _ _ |>.trans (congrArg (trianglePath ≫ ·) (faceHom_action' B 1 0 2))
  · simp only [boundaryComp, Category.assoc, (boundaryAdjunct B).map_comp, lift_map_assoc]
    exact congrArg₂ (fun p q ↦ lift p q ≫
        eComp SSet.{u} (tetraVertex B 0) (tetraVertex B 1) (tetraVertex B 3))
      (congrArg (edgePath 0 1 (by decide) ≫ ·) (faceHom_action' B 3 0 1))
      (congrArg (trianglePath ≫ ·) (faceHom_action' B 0 0 2))
  · exact Category.assoc _ _ _ |>.trans (congrArg (trianglePath ≫ ·) (faceHom_action' B 2 0 2))
  · simp only [boundaryComp, Category.assoc, (boundaryAdjunct B).map_comp, lift_map_assoc]
    exact congrArg₂ (fun p q ↦ lift p q ≫
        eComp SSet.{u} (tetraVertex B 0) (tetraVertex B 2) (tetraVertex B 3))
      (congrArg (trianglePath ≫ ·) (faceHom_action' B 3 0 2))
      (congrArg (edgePath 1 2 (by decide) ≫ ·) (faceHom_action' B 0 1 2))

/-- The sides calculated from the actual triangular faces are the four
restrictions of the endpoint cubical boundary. Coordinates 0 and 1
correspond to the interior vertices 1 and 2 of the tetrahedron. -/
theorem coherentNerveTetrahedronSide_eq {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i j : Fin 2) :
    coherentNerveTetrahedronSide b i j = endpointSquareSide i j ≫ endpointBoundaryMap b :=
  (realizedTetrahedronSide_faces b i j).symm.trans (realizedTetrahedronSide_eq b i j)

private theorem cubeFiller_iff_square {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    Nonempty (CubeFillers b) ↔
      ∃ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ endpointHom b,
        ∀ i j, squareSide i j ≫ s = coherentNerveTetrahedronSide b i j := by
  constructor
  · rintro ⟨⟨s, hs⟩⟩
    refine ⟨squareCubeIso.hom ≫ s, fun i j ↦ ?_⟩
    rw [← Category.assoc, ← endpointSquareSide_ι, Category.assoc, hs,
      coherentNerveTetrahedronSide_eq]
  · rintro ⟨s, hs⟩
    refine ⟨⟨squareCubeIso.inv ≫ s, ?_⟩⟩
    apply endpointSquareSide_hom_ext
    intro i j
    rw [← Category.assoc, endpointSquareSide_ι, Category.assoc, Iso.hom_inv_id_assoc,
      hs, coherentNerveTetrahedronSide_eq]

set_option backward.isDefEq.respectTransparency false in
private theorem cubeFiller_iff_commutes {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) [(endpointHom B).KanComplex]
    {a b c d : (endpointHom B) _⦋0⦌}
    (f : Edge a b) (g : Edge b d) (h : Edge a c) (k : Edge c d)
    (hf : coherentNerveTetrahedronSide B 1 0 = SSet.yonedaEquiv.symm f.edge)
    (hg : coherentNerveTetrahedronSide B 0 1 = SSet.yonedaEquiv.symm g.edge)
    (hh : coherentNerveTetrahedronSide B 0 0 = SSet.yonedaEquiv.symm h.edge)
    (hk : coherentNerveTetrahedronSide B 1 1 = SSet.yonedaEquiv.symm k.edge) :
    Nonempty (CubeFillers B) ↔
      FundamentalGroupoid.homMk f ≫ FundamentalGroupoid.homMk g =
        FundamentalGroupoid.homMk h ≫ FundamentalGroupoid.homMk k := by
  rw [cubeFiller_iff_square]
  constructor
  · rintro ⟨s, hs⟩
    exact square_commutes f g h k s ((hs 1 0).trans hf) ((hs 0 1).trans hg)
      ((hs 0 0).trans hh) ((hs 1 1).trans hk)
  · intro hs
    obtain ⟨s, hs₀, hs₁, hs₂, hs₃⟩ :=
      exists_mappingSpaceSquare_of_fundamentalGroupoid_commutes f g h k hs
    refine ⟨s, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact hs₂.trans hh.symm
    · exact hs₁.trans hg.symm
    · exact hs₀.trans hf.symm
    · exact hs₃.trans hk.symm

set_option backward.isDefEq.respectTransparency false in
/-- The three-dimensional extension criterion for the four prescribed faces
in HTT Proposition 4.4.5.20. In the canonical mapping space, `f` and `h`
represent faces 2 and 1, and `g` and `k` represent the whiskerings of faces
0 and 3. The endpoint of `k` is identified with that of `g` by the enriched
associator. The conclusion fills the original boundary in `C`. -/
theorem exists_tetrahedron_iff_endpointSquare_commutes
    {C : SSet.{u}} [C.Quasicategory] (B : (∂Δ[3] : SSet.{u}) ⟶ C) :
    let B' : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj
        (cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)) :=
      B ≫ topologicalCoherentRealizationAdjunction.unit.app C
    ∀ {a b c d : (endpointHom B') _⦋0⦌}
      (f : Edge a b) (g : Edge b d) (h : Edge a c) (k : Edge c d),
      coherentNerveTetrahedronSide B' 1 0 = SSet.yonedaEquiv.symm f.edge →
      coherentNerveTetrahedronSide B' 0 1 = SSet.yonedaEquiv.symm g.edge →
      coherentNerveTetrahedronSide B' 0 0 = SSet.yonedaEquiv.symm h.edge →
      coherentNerveTetrahedronSide B' 1 1 = SSet.yonedaEquiv.symm k.edge →
      ((∃ s : (Δ[3] : SSet.{u}) ⟶ C, (boundary 3).ι ≫ s = B) ↔
        FundamentalGroupoid.homMk f ≫ FundamentalGroupoid.homMk g =
          FundamentalGroupoid.homMk h ≫ FundamentalGroupoid.homMk k) := by
  intro B' a b c d f g h k hf hg hh hk
  have : (endpointHom B').KanComplex := singularEnrichmentHom_kanComplex _ _ _
  exact (exists_simplex_filling_boundary_iff_coherentRealization_cube B).trans
    (cubeFiller_iff_commutes B' f g h k hf hg hh hk)

/-- The object at an actual vertex of a coherent-nerve tetrahedral boundary. -/
abbrev coherentNerveTetrahedronVertex {E : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj E) (i : Fin 4) :=
  (boundaryAdjunct B).obj (boundaryVertex 2 i)

set_option backward.isDefEq.respectTransparency false in
/-- The printed two-cone equation with the associator written explicitly.
The hypotheses identify the given representatives with the sides of the
actual boundary. In the notation of HTT the two lower sides are `ρₙ` and
`αₙ`, and the upper sides are the whiskerings of `h` and `ρₙ₊₁`. -/
theorem exists_tetrahedron_iff_whiskering
    {C : SSet.{u}} [C.Quasicategory] (B : (∂Δ[3] : SSet.{u}) ⟶ C) :
    let E := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)
    let B' : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj E :=
      B ≫ topologicalCoherentRealizationAdjunction.unit.app C
    let V := coherentNerveTetrahedronVertex B'
    let M (i j : Fin 4) := V i ⟶[SSet.{u}] V j
    ∀ (e₀₁ : (M 0 1) _⦋0⦌) (e₁₂ : (M 1 2) _⦋0⦌) (e₂₃ : (M 2 3) _⦋0⦌)
      (e₀₂ : (M 0 2) _⦋0⦌) (e₁₃ : (M 1 3) _⦋0⦌) (e₀₃ : (M 0 3) _⦋0⦌)
      (τ₀ : Edge e₁₃ (enrichedCompositionVertex e₁₂ e₂₃))
      (τ₁ : Edge e₀₃ (enrichedCompositionVertex e₀₂ e₂₃))
      (τ₂ : Edge e₀₃ (enrichedCompositionVertex e₀₁ e₁₃))
      (τ₃ : Edge e₀₂ (enrichedCompositionVertex e₀₁ e₁₂)),
      let g := enrichedCompositionEdge (Edge.id e₀₁) τ₀
      let k := enrichedCompositionEdge τ₃ (Edge.id e₂₃)
      let ha := enrichedCompositionVertex_assoc (E := E)
        (w := V 0) (x := V 1) (y := V 2) (z := V 3) e₀₁ e₁₂ e₂₃
      coherentNerveTetrahedronSide B' 1 0 = SSet.yonedaEquiv.symm τ₂.edge →
      coherentNerveTetrahedronSide B' 0 1 = SSet.yonedaEquiv.symm g.edge →
      coherentNerveTetrahedronSide B' 0 0 = SSet.yonedaEquiv.symm τ₁.edge →
      coherentNerveTetrahedronSide B' 1 1 = SSet.yonedaEquiv.symm k.edge →
      ((∃ s : (Δ[3] : SSet.{u}) ⟶ C, (boundary 3).ι ≫ s = B) ↔
        SSet.FundamentalGroupoid.homMk τ₂ ≫ SSet.FundamentalGroupoid.homMk g =
          SSet.FundamentalGroupoid.homMk τ₁ ≫ SSet.FundamentalGroupoid.homMk k ≫
            eqToHom (congrArg (fun p : (M 0 3) _⦋0⦌ ↦ SSet.FundamentalGroupoid.mk p) ha)) := by
  intro E B' V M e₀₁ e₁₂ e₂₃ e₀₂ e₁₃ e₀₃ τ₀ τ₁ τ₂ τ₃ g k ha hf hg hh hk
  let k' : Edge (enrichedCompositionVertex e₀₂ e₂₃)
      (enrichedCompositionVertex e₀₁ (enrichedCompositionVertex e₁₂ e₂₃)) :=
    Edge.mk k.edge k.src_eq (k.tgt_eq.trans ha)
  have he := homMk_comp_eqToHom k k' ha rfl
  rw [he]
  exact exists_tetrahedron_iff_endpointSquare_commutes B τ₂ g τ₁ k' hf hg hh hk

private abbrev sideSimplex {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i j : Fin 2) :=
  SSet.yonedaEquiv (coherentNerveTetrahedronSide B i j)

theorem coherentNerveTetrahedronSide_corner {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i j : Fin 2) :
    (endpointHom B).δ j.rev (SSet.yonedaEquiv (coherentNerveTetrahedronSide B 0 i)) =
      (endpointHom B).δ i.rev (SSet.yonedaEquiv (coherentNerveTetrahedronSide B 1 j)) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← stdSimplex.δ_comp_yonedaEquiv_symm]
  simp only [Equiv.symm_apply_apply, coherentNerveTetrahedronSide_eq, ← Category.assoc]
  congr 1
  apply (cancel_mono (simplicialCubeBoundary 2).ι).mp
  rw [Category.assoc, Category.assoc, endpointSquareSide_ι, endpointSquareSide_ι,
    ← Category.assoc (stdSimplex.δ _), ← Category.assoc (stdSimplex.δ _)]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k
  all_goals fin_cases k; fin_cases i <;> fin_cases j <;> rfl

/-- The groupoid equation for the actual four sides of a tetrahedral boundary.
In diagram order, it compares face 2 followed by the whiskering of face 0
with face 1 followed by the whiskering of face 3. -/
@[no_expose] def CoherentNerveTetrahedronCommutes {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) : Prop :=
  let M := endpointHom B
  let a := M.δ 1 (sideSimplex B 1 0)
  let b := M.δ 0 (sideSimplex B 1 0)
  let c := M.δ 1 (sideSimplex B 1 1)
  let d := M.δ 0 (sideSimplex B 1 1)
  let f : Edge a b := Edge.mk (sideSimplex B 1 0) rfl rfl
  let g : Edge b d := Edge.mk (sideSimplex B 0 1) (coherentNerveTetrahedronSide_corner B 1 0) (coherentNerveTetrahedronSide_corner B 1 1)
  let h : Edge a c := Edge.mk (sideSimplex B 0 0) (coherentNerveTetrahedronSide_corner B 0 0) (coherentNerveTetrahedronSide_corner B 0 1)
  let k : Edge c d := Edge.mk (sideSimplex B 1 1) rfl rfl
  FundamentalGroupoid.homMk f ≫ FundamentalGroupoid.homMk g =
    FundamentalGroupoid.homMk h ≫ FundamentalGroupoid.homMk k

private theorem cubeFiller_iff_coherentNerveTetrahedronCommutes
    {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) [(endpointHom B).KanComplex] :
    Nonempty (CubeFillers B) ↔ CoherentNerveTetrahedronCommutes B := by
  unfold CoherentNerveTetrahedronCommutes
  dsimp only
  apply cubeFiller_iff_commutes B
  all_goals exact (Equiv.symm_apply_apply _ _).symm

/-- The tetrahedral extension criterion directly in a coherent nerve. -/
theorem exists_nerveTetrahedron_iff_coherentNerveTetrahedronCommutes
    {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) [(endpointHom B).KanComplex] :
    Nonempty (NerveFillers B) ↔ CoherentNerveTetrahedronCommutes B :=
  (fillerEquiv B).nonempty_congr.trans (cubeFiller_iff_coherentNerveTetrahedronCommutes B)

/-- Every actual simplex gives a commuting endpoint square in its coherent nerve. -/
theorem coherentNerveTetrahedronCommutes_of_simplex {D : SmallSimplicialCategory.{u}}
    (Q : (Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D)
    (hKan : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex) :
    CoherentNerveTetrahedronCommutes ((boundary 3).ι ≫ Q) := by
  let B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D := (boundary 3).ι ≫ Q
  let _ : (endpointHom B).KanComplex := hKan _ _
  exact (exists_nerveTetrahedron_iff_coherentNerveTetrahedronCommutes B).1 ⟨⟨Q, rfl⟩⟩

/-- Each actual tetrahedron in a triangle prism yields a commuting square
in the same enrichment as the prism. -/
theorem coherentNerveTrianglePrism_tetrahedron_commutes {D : SmallSimplicialCategory.{u}}
    (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj D) (k : Fin 3)
    (hKan : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex) :
    CoherentNerveTetrahedronCommutes ((boundary 3).ι ≫ prismSimplex k ≫ H) := by
  let t := prismSimplex k ≫ H
  let B := (boundary 3).ι ≫ t
  let : (endpointHom B).KanComplex := hKan _ _
  exact (exists_nerveTetrahedron_iff_coherentNerveTetrahedronCommutes B).1 ⟨⟨t, rfl⟩⟩

@[no_expose] def tetraTrianglePath {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4) :
    (Δ[1] : SSet.{u}) ⟶
      (coherentNerveTetrahedronVertex B (i.succAbove 0) ⟶[SSet.{u}]
        coherentNerveTetrahedronVertex B (i.succAbove 2)) :=
  trianglePath ≫ tetraFaceMap B i 0 2

@[no_expose] def tetraSidePrecomposePath {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    (Δ[1] : SSet.{u}) ⟶ endpointHom B :=
  lift (edgePath 0 1 (by decide) ≫ tetraFaceMap B 3 0 1) (tetraTrianglePath B 0) ≫
    eComp SSet.{u} (tetraVertex B 0) (tetraVertex B 1) (tetraVertex B 3)

@[no_expose] def tetraSidePostcomposePath {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    (Δ[1] : SSet.{u}) ⟶ endpointHom B :=
  lift (tetraTrianglePath B 3) (edgePath 1 2 (by decide) ≫ tetraFaceMap B 0 1 2) ≫
    eComp SSet.{u} (tetraVertex B 0) (tetraVertex B 2) (tetraVertex B 3)

/-- The edge of a tetrahedral face, regarded as a path in the corresponding Hom object. -/
private def tetraFaceEdgePath {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4)
    (j k : Fin 3) (hjk : j ≤ k) :
    (Δ[1] : SSet.{u}) ⟶
      (tetraVertex B (i.succAbove j) ⟶[SSet.{u}] tetraVertex B (i.succAbove k)) :=
  edgePath j k hjk ≫ tetraFaceMap B i j k

set_option backward.isDefEq.respectTransparency false in
private theorem tetraTrianglePath_degenerate {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4)
    {s : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D} {l : Fin 2}
    (h : boundary.ι i ≫ B = stdSimplex.σ l ≫ s) :
    ∃ a, tetraTrianglePath B i = SSet.const a := by
  have hp : ∃ a, coherentNerveTrianglePath (boundary.ι i ≫ B) = SSet.const a := by
    rw [h]
    exact coherentNerveTrianglePath_degenerate s l
  obtain ⟨a, ha⟩ := hp
  unfold tetraTrianglePath tetraFaceMap
  rw [← Category.assoc]
  change ∃ a, coherentNerveTrianglePath (boundary.ι i ≫ B) ≫ _ = SSet.const a
  rw [ha, SSet.const_comp]
  exact ⟨_, rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem tetraTrianglePath_to_edge {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4)
    {b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D}
    (t : NerveFillers b) (ht : boundary.ι i ≫ B = t.val) :
    ∃ h : (coherentNerveTetrahedronVertex B (i.succAbove 0) ⟶[SSet.{u}] coherentNerveTetrahedronVertex B (i.succAbove 2)) =
        endpointHom b,
      tetraTrianglePath B i ≫ eqToHom h =
        SSet.yonedaEquiv.symm (coherentNerveTriangleEdge b t).edge := by
  obtain ⟨h, hh⟩ := coherentNerveTriangleEdge_path b t
  have hh' : ∃ k, coherentNerveTrianglePath (boundary.ι i ≫ B) ≫ eqToHom k =
      SSet.yonedaEquiv.symm (coherentNerveTriangleEdge b t).edge := by
    rw [ht]
    exact ⟨h, hh.symm⟩
  obtain ⟨k, hk⟩ := hh'
  let hFace := congrArg₂ (fun x y : D ↦ x ⟶[SSet.{u}] y)
    (tetraFaceObjEq B i 0) (tetraFaceObjEq B i 2)
  refine ⟨hFace.symm.trans k, ?_⟩
  change (coherentNerveTrianglePath (boundary.ι i ≫ B) ≫ eqToHom hFace) ≫
    eqToHom (hFace.symm.trans k) = _
  rw [Category.assoc, eqToHom_trans]
  exact hk

set_option backward.isDefEq.respectTransparency false in
private theorem tetraFaceEdge_degenerate_id {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4)
    {s : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D} {l : Fin 2}
    (h : boundary.ι i ≫ B = stdSimplex.σ l ≫ s) :
    ∃ hxy : tetraVertex B (i.succAbove l.castSucc) = tetraVertex B (i.succAbove l.succ),
      edgePath l.castSucc l.succ (Fin.castSucc_le_succ l) ≫
          tetraFaceMap B i l.castSucc l.succ =
        toUnit _ ≫ eId SSet.{u} (tetraVertex B (i.succAbove l.castSucc)) ≫
          eqToHom (congrArg (fun y : D ↦
            tetraVertex B (i.succAbove l.castSucc) ⟶[SSet.{u}] y) hxy) := by
  let j := l.castSucc
  let k := l.succ
  let F : cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ D := SSet.yonedaEquiv s
  let G := cosimplicialThickening.{u}.map (SimplexCategory.σ l)
  let A : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ D := SSet.yonedaEquiv (boundary.ι i ≫ B)
  have hA : A = G ≫ F := (congrArg SSet.yonedaEquiv h).trans
    (SSet.yonedaEquiv_naturality (SimplexCategory.σ l) s).symm
  have hG : G.obj (node j) = G.obj (node k) := by
    fin_cases l <;> rfl
  let x := tetraVertex B (i.succAbove j)
  let y := tetraVertex B (i.succAbove k)
  have hx : F.obj (G.obj (node j)) = x :=
    (congrArg (fun E : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ D ↦ E.obj (node j)) hA).symm.trans
      (tetraFaceObjEq B i j)
  have hy : F.obj (G.obj (node k)) = y :=
    (congrArg (fun E : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ D ↦ E.obj (node k)) hA).symm.trans
      (tetraFaceObjEq B i k)
  refine ⟨hx.symm.trans ((congrArg F.obj hG).trans hy), ?_⟩
  have hm := RealizedCoherentBoundary.map_eq_of_eq hA.symm (node j) (node k)
  have hf : tetraFaceMap B i j k =
      G.map (node j) (node k) ≫ F.map _ _ ≫
        eqToHom (congrArg₂ (fun a b : D ↦ a ⟶[SSet.{u}] b) hx hy) := by
    unfold tetraFaceMap
    rw [← hm]
    simp only [Category.assoc, eqToHom_trans]
    rfl
  rw [hf]
  let a : Thick.{u} 1 := G.obj (node j)
  let b' : Thick.{u} 1 := G.obj (node k)
  have hg : edgePath j k (Fin.castSucc_le_succ l) ≫ G.map (node j) (node k) =
      toUnit _ ≫ eId SSet.{u} a ≫
        eqToHom (congrArg (fun z ↦ a ⟶[SSet.{u}] z) hG) := by
    have hsub (a b : Thick.{u} 1) (hab : a = b) : Subsingleton (Path a b) := by
      subst b
      exact SimplicialThickening.Path.subsingleton_of_forall_not_lt
        (fun _ h h' ↦ (lt_irrefl _) (h.trans h'))
    let _ := hsub a b' hG
    exact SimplicialThickening.hom_ext_of_subsingleton _ _
  rw [← Category.assoc (edgePath ..), hg]
  have hid (a b : cosimplicialThickening.{u}.obj ⦋1⦌) (hab : a = b)
      (x y : D) (hx : F.obj a = x) (hy : F.obj b = y) :
      (toUnit (Δ[1] : SSet.{u}) ≫ eId SSet.{u} a ≫
          eqToHom (congrArg (fun z ↦ a ⟶[SSet.{u}] z) hab)) ≫ F.map a b ≫
          eqToHom (congrArg₂ (fun p q : D ↦ p ⟶[SSet.{u}] q) hx hy) =
        toUnit _ ≫ eId SSet.{u} x ≫ eqToHom
          (congrArg (fun z : D ↦ x ⟶[SSet.{u}] z)
            (hx.symm.trans ((congrArg F.obj hab).trans hy))) := by
    subst b x y
    simp only [eqToHom_refl, Category.comp_id, Category.assoc,
      EnrichedFunctor.map_id]
  exact hid _ _ hG x y hx hy

set_option backward.isDefEq.respectTransparency false in
private theorem lift_const {A M N : SSet.{u}} (a : M _⦋0⦌) (b : N _⦋0⦌) :
    lift (SSet.const (X := A) a) (SSet.const b) = SSet.const (a, b) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, SSet.const_comp]
    rfl
  · rw [lift_snd, SSet.const_comp]
    rfl

private theorem yonedaEquiv_const_path {M : SSet.{u}} (a : M _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const a : (Δ[1] : SSet.{u}) ⟶ M) = (Edge.id a).edge := by
  rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
    SSet.yonedaEquiv_const, Edge.id_edge]

set_option backward.isDefEq.respectTransparency false in
private theorem edgePath_const {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j) :
    ∃ a, edgePath.{u} i j h = SSet.const a := by
  refine ⟨nerveEquiv.symm (endpoint i j h), SSet.yonedaEquiv.injective ?_⟩
  rw [edgePath, Equiv.apply_symm_apply, yonedaEquiv_const_path]
  exact congrArg Edge.edge (nerve.edgeMk_id (endpoint i j h))

set_option backward.isDefEq.respectTransparency false in
private theorem lift_precompose_id {D : SmallSimplicialCategory.{u}} {A : SSet.{u}}
    {x y z : D} (h : x = y) (p : A ⟶ (y ⟶[SSet.{u}] z)) :
    lift (toUnit A ≫ eId SSet.{u} x ≫ eqToHom (congrArg (fun t ↦ x ⟶[SSet.{u}] t) h)) p ≫
        eComp SSet.{u} x y z =
      p ≫ eqToHom (congrArg (fun t ↦ t ⟶[SSet.{u}] z) h.symm) := by
  subst y
  have hLift : lift (toUnit A) p = p ≫ (λ_ (x ⟶[SSet.{u}] z)).inv := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  simp only [eqToHom_refl, Category.comp_id]
  rw [← lift_whiskerRight, hLift]
  simp only [Category.assoc, e_id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem lift_postcompose_id {D : SmallSimplicialCategory.{u}} {A : SSet.{u}}
    {x y z : D} (h : y = z) (p : A ⟶ (x ⟶[SSet.{u}] y)) :
    lift p (toUnit A ≫ eId SSet.{u} y ≫ eqToHom (congrArg (fun t ↦ y ⟶[SSet.{u}] t) h)) ≫
        eComp SSet.{u} x y z =
      p ≫ eqToHom (congrArg (fun t ↦ x ⟶[SSet.{u}] t) h) := by
  subst z
  have hLift : lift p (toUnit A) = p ≫ (ρ_ (x ⟶[SSet.{u}] y)).inv := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  simp only [eqToHom_refl, Category.comp_id]
  rw [← lift_whiskerLeft, hLift]
  simp only [Category.assoc, e_comp_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem tetraSide_postcompose_constant {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D)
    (h : ∃ a, tetraTrianglePath B 3 = SSet.const a) :
    ∃ a, coherentNerveTetrahedronSide B 1 1 = SSet.const a := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := edgePath_const.{u} (1 : Fin 3) 2 (by decide)
  change ∃ c, lift (tetraTrianglePath B 3)
      (edgePath 1 2 (by decide) ≫ tetraFaceMap B 0 1 2) ≫ _ = SSet.const c
  rw [ha, hb, SSet.const_comp, lift_const, SSet.const_comp]
  exact ⟨_, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem tetraSide_precompose_constant {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D)
    (h : ∃ a, tetraTrianglePath B 0 = SSet.const a) :
    ∃ a, coherentNerveTetrahedronSide B 0 1 = SSet.const a := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := edgePath_const.{u} (0 : Fin 3) 1 (by decide)
  change ∃ c, lift (edgePath 0 1 (by decide) ≫ tetraFaceMap B 3 0 1)
      (tetraTrianglePath B 0) ≫ _ = SSet.const c
  rw [ha, hb, SSet.const_comp, lift_const, SSet.const_comp]
  exact ⟨_, rfl⟩

theorem coherentNerveTetrahedronCommutes_map {D : SmallSimplicialCategory.{u}}
    {B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D} [(endpointHom B).KanComplex]
    (hs : CoherentNerveTetrahedronCommutes B) {M : SSet.{u}} (c : endpointHom B ⟶ M)
    {a b d e : M _⦋0⦌} (f : Edge a b) (g : Edge b e) (h : Edge a d) (k : Edge d e)
    (hf : coherentNerveTetrahedronSide B 1 0 ≫ c = SSet.yonedaEquiv.symm f.edge)
    (hg : coherentNerveTetrahedronSide B 0 1 ≫ c = SSet.yonedaEquiv.symm g.edge)
    (hh : coherentNerveTetrahedronSide B 0 0 ≫ c = SSet.yonedaEquiv.symm h.edge)
    (hk : coherentNerveTetrahedronSide B 1 1 ≫ c = SSet.yonedaEquiv.symm k.edge) :
    FundamentalGroupoid.homMk f ≫ FundamentalGroupoid.homMk g =
      FundamentalGroupoid.homMk h ≫ FundamentalGroupoid.homMk k := by
  obtain ⟨s, hside⟩ := (cubeFiller_iff_square B).1
    ((cubeFiller_iff_coherentNerveTetrahedronCommutes B).2 hs)
  have side (i j : Fin 2) : squareSide i j ≫ (s ≫ c) = coherentNerveTetrahedronSide B i j ≫ c :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (hside i j))
  exact square_commutes f g h k (s ≫ c) ((side 1 0).trans hf) ((side 0 1).trans hg)
    ((side 0 0).trans hh) ((side 1 1).trans hk)

set_option backward.isDefEq.respectTransparency false in
private theorem tetraSide_corner_map {D : SmallSimplicialCategory.{u}}
    {B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D}
    {M : SSet.{u}} (c : endpointHom B ⟶ M) (i j : Fin 2) :
    stdSimplex.δ j.rev ≫ (coherentNerveTetrahedronSide B 0 i ≫ c) =
      stdSimplex.δ i.rev ≫ (coherentNerveTetrahedronSide B 1 j ≫ c) := by
  have h := congrArg SSet.yonedaEquiv.symm (coherentNerveTetrahedronSide_corner B i j)
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← stdSimplex.δ_comp_yonedaEquiv_symm,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  rw [← Category.assoc, ← Category.assoc, h]

private theorem edgeMap_δ {M : SSet.{u}} {a b : M _⦋0⦌} (e : Edge a b) (i : Fin 2) :
    stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge =
      SSet.yonedaEquiv.symm (if i = 0 then b else a) := by
  rw [stdSimplex.δ_comp_yonedaEquiv_symm]
  congr 1
  fin_cases i
  · exact e.tgt_eq
  · exact e.src_eq

private theorem const_path_eq_edge_id {M N : SSet.{u}} {p : (Δ[1] : SSet.{u}) ⟶ M}
    (hp : ∃ a, p = SSet.const a) (c : M ⟶ N) (i : Fin 2) {a : N _⦋0⦌}
    (ha : stdSimplex.δ i ≫ (p ≫ c) = SSet.yonedaEquiv.symm a) :
    p ≫ c = SSet.yonedaEquiv.symm (Edge.id a).edge := by
  obtain ⟨v, rfl⟩ := hp
  rw [SSet.const_comp, SSet.comp_const, SSet.yonedaEquiv_symm_zero] at ha
  have hv : c.app (op ⦋0⦌) v = a :=
    SSet.yonedaEquiv.symm.injective (by simpa only [SSet.yonedaEquiv_symm_zero] using ha)
  rw [SSet.const_comp, hv]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, yonedaEquiv_const_path]

set_option backward.isDefEq.respectTransparency false in
private theorem trianglePrism_face_fills {Q : SSet.{u}}
    (B : (∂Δ[2] : SSet.{u}) ⟶ Q) (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Q)
    (hH : ((boundary 2).ι ▷ (Δ[1] : SSet.{u})) ≫ H = fst _ _ ≫ B)
    (p : (Δ[2] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[1]) (hp : p ≫ fst _ _ = 𝟙 _) :
    (boundary 2).ι ≫ p ≫ H = B := by
  let q := lift (𝟙 (∂Δ[2] : SSet.{u})) ((boundary 2).ι ≫ p ≫ snd _ _)
  have hq : q ≫ ((boundary 2).ι ▷ (Δ[1] : SSet.{u})) = (boundary 2).ι ≫ p := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [q, Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.id_comp,
        hp, Category.comp_id]
    · simp [q]
  rw [← Category.assoc, ← hq, Category.assoc, hH, lift_fst_assoc, Category.id_comp]

private abbrev triangleClass {D : SmallSimplicialCategory.{u}}
    {B : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D} (t : NerveFillers B) :=
  FundamentalGroupoid.homMk (coherentNerveTriangleEdge B t)

set_option backward.isDefEq.respectTransparency false in
/-- The endpoint-square commutation relation, mapped directly to the homotopy category of any
simplicial set. -/
theorem coherentNerveTetrahedronCommutes_map_homotopyCategory
    {D : SmallSimplicialCategory.{u}}
    {B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D} [(endpointHom B).KanComplex]
    (hs : CoherentNerveTetrahedronCommutes B) {M : SSet.{u}} (c : endpointHom B ⟶ M)
    {a b d e : M _⦋0⦌} (f : Edge a b) (g : Edge b e) (h : Edge a d) (k : Edge d e)
    (hf : coherentNerveTetrahedronSide B 1 0 ≫ c = SSet.yonedaEquiv.symm f.edge)
    (hg : coherentNerveTetrahedronSide B 0 1 ≫ c = SSet.yonedaEquiv.symm g.edge)
    (hh : coherentNerveTetrahedronSide B 0 0 ≫ c = SSet.yonedaEquiv.symm h.edge)
    (hk : coherentNerveTetrahedronSide B 1 1 ≫ c = SSet.yonedaEquiv.symm k.edge) :
    HomotopyCategory.homMk f ≫ HomotopyCategory.homMk g =
      HomotopyCategory.homMk h ≫ HomotopyCategory.homMk k := by
  obtain ⟨s, hside⟩ := (cubeFiller_iff_square B).1
    ((cubeFiller_iff_coherentNerveTetrahedronCommutes B).2 hs)
  have side (i j : Fin 2) : squareSide i j ≫ (s ≫ c) = coherentNerveTetrahedronSide B i j ≫ c :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (hside i j))
  exact square_commutes_homotopyCategory f g h k (s ≫ c) ((side 1 0).trans hf)
    ((side 0 1).trans hg) ((side 0 0).trans hh) ((side 1 1).trans hk)
set_option backward.isDefEq.respectTransparency false in
private theorem prismFirstTetrahedron_class {D : SmallSimplicialCategory.{u}}
    {A : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D} [(endpointHom A).KanComplex]
    {B : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D}
    (t t' : NerveFillers B) (hs : CoherentNerveTetrahedronCommutes A)
    (h₃ : boundary.ι 3 ≫ A = t.val) (h₂ : boundary.ι 2 ≫ A = t'.val)
    (h₀ : boundary.ι 0 ≫ A = stdSimplex.σ (1 : Fin 2) ≫ boundary.ι 0 ≫ B)
    (h₁ : boundary.ι 1 ≫ A = stdSimplex.σ (1 : Fin 2) ≫ boundary.ι 1 ≫ B) :
    triangleClass t = triangleClass t' := by
  obtain ⟨e, he⟩ := tetraTrianglePath_to_edge A 2 t' h₂
  obtain ⟨_, he'⟩ := tetraTrianglePath_to_edge A 3 t h₃
  obtain ⟨hy, hid⟩ := tetraFaceEdge_degenerate_id A 0 h₀
  change tetraVertex A 2 = tetraVertex A 3 at hy
  change edgePath 1 2 (by decide) ≫ tetraFaceMap A 0 1 2 =
    toUnit _ ≫ eId SSet.{u} (tetraVertex A 2) ≫
      eqToHom (congrArg (fun z : D ↦ tetraVertex A 2 ⟶[SSet.{u}] z) hy) at hid
  let c : endpointHom A ⟶ endpointHom B := eqToHom e
  let p := coherentNerveTriangleEdge B t
  let q := coherentNerveTriangleEdge B t'
  have hf : coherentNerveTetrahedronSide A 1 0 ≫ c = SSet.yonedaEquiv.symm q.edge := he
  have hk : coherentNerveTetrahedronSide A 1 1 ≫ c = SSet.yonedaEquiv.symm p.edge := by
    change (lift (tetraTrianglePath A 3) (edgePath 1 2 (by decide) ≫ tetraFaceMap A 0 1 2) ≫
      eComp SSet.{u} (tetraVertex A 0) (tetraVertex A 2) (tetraVertex A 3)) ≫ eqToHom e = _
    rw [hid, lift_postcompose_id (D := D) (x := tetraVertex A 0) hy (tetraTrianglePath A 3),
      Category.assoc, eqToHom_trans]
    exact he'
  have hg := const_path_eq_edge_id
    (tetraSide_precompose_constant A (tetraTrianglePath_degenerate A 0 h₀)) c 1
    ((tetraSide_corner_map c 1 0).trans (by rw [hf]; exact edgeMap_δ q 0))
  have hh := const_path_eq_edge_id
    (show ∃ a, coherentNerveTetrahedronSide A 0 0 = SSet.const a from
      tetraTrianglePath_degenerate A 1 h₁) c 1
    ((tetraSide_corner_map c 0 0).trans (by rw [hf]; exact edgeMap_δ q 1))
  simpa only [FundamentalGroupoid.homMk_id, Category.id_comp, Category.comp_id] using
    (coherentNerveTetrahedronCommutes_map hs c q (Edge.id _) (Edge.id _) p hf hg hh hk).symm

set_option backward.isDefEq.respectTransparency false in
private theorem prismMiddleTetrahedron_class {D : SmallSimplicialCategory.{u}}
    {A : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D} [(endpointHom A).KanComplex]
    {B : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D}
    (t t' : NerveFillers B) (hs : CoherentNerveTetrahedronCommutes A)
    (h₂ : boundary.ι 2 ≫ A = t.val) (h₁ : boundary.ι 1 ≫ A = t'.val)
    (h₀ : boundary.ι 0 ≫ A = stdSimplex.σ (0 : Fin 2) ≫ boundary.ι 0 ≫ B)
    (h₃ : boundary.ι 3 ≫ A = stdSimplex.σ (1 : Fin 2) ≫ boundary.ι 2 ≫ B) :
    triangleClass t = triangleClass t' := by
  obtain ⟨e, he⟩ := tetraTrianglePath_to_edge A 2 t h₂
  obtain ⟨_, he'⟩ := tetraTrianglePath_to_edge A 1 t' h₁
  let c : endpointHom A ⟶ endpointHom B := eqToHom e
  let p := coherentNerveTriangleEdge B t
  let q := coherentNerveTriangleEdge B t'
  have hf : coherentNerveTetrahedronSide A 1 0 ≫ c = SSet.yonedaEquiv.symm p.edge := he
  have hh : coherentNerveTetrahedronSide A 0 0 ≫ c = SSet.yonedaEquiv.symm q.edge := he'
  have hg := const_path_eq_edge_id
    (tetraSide_precompose_constant A (tetraTrianglePath_degenerate A 0 h₀)) c 1
    ((tetraSide_corner_map c 1 0).trans (by rw [hf]; exact edgeMap_δ p 0))
  have hk := const_path_eq_edge_id
    (tetraSide_postcompose_constant A (tetraTrianglePath_degenerate A 3 h₃)) c 1
    ((tetraSide_corner_map c 0 1).symm.trans (by rw [hh]; exact edgeMap_δ q 0))
  simpa only [FundamentalGroupoid.homMk_id, Category.comp_id] using
    coherentNerveTetrahedronCommutes_map hs c p (Edge.id _) q (Edge.id _) hf hg hh hk

set_option backward.isDefEq.respectTransparency false in
private theorem prismLastTetrahedron_class {D : SmallSimplicialCategory.{u}}
    {A : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D} [(endpointHom A).KanComplex]
    {B : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D}
    (t t' : NerveFillers B) (hs : CoherentNerveTetrahedronCommutes A)
    (h₁ : boundary.ι 1 ≫ A = t.val) (h₀ : boundary.ι 0 ≫ A = t'.val)
    (h₃ : boundary.ι 3 ≫ A = stdSimplex.σ (0 : Fin 2) ≫ boundary.ι 2 ≫ B)
    (h₂ : boundary.ι 2 ≫ A = stdSimplex.σ (0 : Fin 2) ≫ boundary.ι 1 ≫ B) :
    triangleClass t = triangleClass t' := by
  obtain ⟨e, he⟩ := tetraTrianglePath_to_edge A 1 t h₁
  obtain ⟨_, he'⟩ := tetraTrianglePath_to_edge A 0 t' h₀
  obtain ⟨hx, hid⟩ := tetraFaceEdge_degenerate_id A 3 h₃
  change tetraVertex A 0 = tetraVertex A 1 at hx
  change edgePath 0 1 (by decide) ≫ tetraFaceMap A 3 0 1 =
    toUnit _ ≫ eId SSet.{u} (tetraVertex A 0) ≫
      eqToHom (congrArg (fun z : D ↦ tetraVertex A 0 ⟶[SSet.{u}] z) hx) at hid
  let c : endpointHom A ⟶ endpointHom B := eqToHom e
  let p := coherentNerveTriangleEdge B t
  let q := coherentNerveTriangleEdge B t'
  have hh : coherentNerveTetrahedronSide A 0 0 ≫ c = SSet.yonedaEquiv.symm p.edge := he
  have hg : coherentNerveTetrahedronSide A 0 1 ≫ c = SSet.yonedaEquiv.symm q.edge := by
    change (lift (edgePath 0 1 (by decide) ≫ tetraFaceMap A 3 0 1) (tetraTrianglePath A 0) ≫
      eComp SSet.{u} (tetraVertex A 0) (tetraVertex A 1) (tetraVertex A 3)) ≫ eqToHom e = _
    rw [hid, lift_precompose_id (D := D) (z := tetraVertex A 3) hx (tetraTrianglePath A 0),
      Category.assoc, eqToHom_trans]
    exact he'
  have hf := const_path_eq_edge_id
    (show ∃ a, coherentNerveTetrahedronSide A 1 0 = SSet.const a from
      tetraTrianglePath_degenerate A 2 h₂) c 1
    ((tetraSide_corner_map c 0 0).symm.trans (by rw [hh]; exact edgeMap_δ p 1))
  have hk := const_path_eq_edge_id
    (tetraSide_postcompose_constant A (tetraTrianglePath_degenerate A 3 h₃)) c 0
    ((tetraSide_corner_map c 1 1).symm.trans (by rw [hg]; exact edgeMap_δ q 0))
  simpa only [FundamentalGroupoid.homMk_id, Category.id_comp, Category.comp_id] using
    (coherentNerveTetrahedronCommutes_map hs c (Edge.id _) q p (Edge.id _) hf hg hh hk).symm

set_option backward.isDefEq.respectTransparency false in
/-- The side coming from face `2` is the long-Hom path of that face. -/
theorem coherentNerveTetrahedronSide_one_zero_eq {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    coherentNerveTetrahedronSide B 1 0 = tetraTrianglePath B 2 := by
  simp [coherentNerveTetrahedronSide, tetraTrianglePath]

/-- The side coming from face `1` is the long-Hom path of that face. -/
theorem coherentNerveTetrahedronSide_zero_zero_eq {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    coherentNerveTetrahedronSide B 0 0 = tetraTrianglePath B 1 := by
  simp [coherentNerveTetrahedronSide, tetraTrianglePath]
  rfl

/-- The side coming from face `0` is the precomposition whiskering of faces `3` and `0`. -/
theorem coherentNerveTetrahedronSide_zero_one_eq {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    coherentNerveTetrahedronSide B 0 1 = tetraSidePrecomposePath B := by
  simp [coherentNerveTetrahedronSide, tetraSidePrecomposePath, tetraTrianglePath]

/-- The side coming from face `3` is the postcomposition whiskering of faces `3` and `0`. -/
theorem coherentNerveTetrahedronSide_one_one_eq {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    coherentNerveTetrahedronSide B 1 1 = tetraSidePostcomposePath B := by
  simp [coherentNerveTetrahedronSide, tetraSidePostcomposePath, tetraTrianglePath]

/-- A prism fixing the entire boundary preserves the class of the oriented
long-Hom edge in the fundamental groupoid of the same `endpointHom B`. -/
theorem coherentNerveTriangleClass_eq_of_prism {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (s t : NerveFillers B)
    (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj D)
    (h₀ : SSet.ι₀ ≫ H = s.val) (h₁ : SSet.ι₁ ≫ H = t.val)
    (hH : ((boundary 2).ι ▷ (Δ[1] : SSet.{u})) ≫ H = fst _ _ ≫ B)
    (hKan : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex) :
    FundamentalGroupoid.homMk (coherentNerveTriangleEdge B s) =
      FundamentalGroupoid.homMk (coherentNerveTriangleEdge B t) := by
  let T (k : Fin 3) := prismSimplex k ≫ H
  let A (k : Fin 3) := (boundary 3).ι ≫ T k
  have face (k : Fin 3) (i : Fin 4) : boundary.ι i ≫ A k = stdSimplex.δ i ≫ T k :=
    boundary.ι_ι_assoc i (T k)
  obtain ⟨hFirst, hShared₂, hShared₁, hLast, _⟩ := trianglePrism_tetrahedra B H hH
  let s₂ : NerveFillers B := ⟨stdSimplex.δ 2 ≫ T 2, by
    dsimp only [T]
    rw [← Category.assoc (stdSimplex.δ 2)]
    exact trianglePrism_face_fills B H hH (stdSimplex.δ 2 ≫ prismSimplex 2)
      (prism_comp_face_fst 2 2 (𝟙 _) (fun j ↦ by fin_cases j <;> rfl))⟩
  let s₁ : NerveFillers B := ⟨stdSimplex.δ 1 ≫ T 1, by
    dsimp only [T]
    rw [← Category.assoc (stdSimplex.δ 1)]
    exact trianglePrism_face_fills B H hH (stdSimplex.δ 1 ≫ prismSimplex 1)
      (prism_comp_face_fst 1 1 (𝟙 _) (fun j ↦ by fin_cases j <;> rfl))⟩
  have degenerate (k : Fin 3) (i : Fin 4) (j : Fin 3) (l : Fin 2)
      (h : ∀ a : Fin 3, (prismWalk k (i.succAbove a)).1 =
        (SSet.yonedaEquiv (stdSimplex.σ l ≫ stdSimplex.δ j : (Δ[2] : SSet.{u}) ⟶ Δ[2])) a) :
      boundary.ι i ≫ A k = stdSimplex.σ l ≫ boundary.ι j ≫ B :=
    (face k i).trans (trianglePrism_degenerate_face B H hH k i j l
      (prism_comp_face_fst k i _ h))
  have commutes (k : Fin 3) : CoherentNerveTetrahedronCommutes (A k) :=
    coherentNerveTrianglePrism_tetrahedron_commutes H k hKan
  calc
    triangleClass s = triangleClass s₂ := by
      let _ : (endpointHom (A 2)).KanComplex := hKan _ _
      exact prismFirstTetrahedron_class s s₂ (commutes 2)
        ((face 2 3).trans (hFirst.trans h₀)) (face 2 2)
        (degenerate 2 0 0 1 (fun j ↦ by fin_cases j <;> rfl))
        (degenerate 2 1 1 1 (fun j ↦ by fin_cases j <;> rfl))
    _ = triangleClass s₁ := by
      let _ : (endpointHom (A 1)).KanComplex := hKan _ _
      exact prismMiddleTetrahedron_class s₂ s₁ (commutes 1)
        ((face 1 2).trans hShared₂.symm) (face 1 1)
        (degenerate 1 0 0 0 (fun j ↦ by fin_cases j <;> rfl))
        (degenerate 1 3 2 1 (fun j ↦ by fin_cases j <;> rfl))
    _ = triangleClass t := by
      let _ : (endpointHom (A 0)).KanComplex := hKan _ _
      exact prismLastTetrahedron_class s₁ t (commutes 0)
        ((face 0 1).trans hShared₁.symm) ((face 0 0).trans (hLast.trans h₁))
        (degenerate 0 3 2 0 (fun j ↦ by fin_cases j <;> rfl))
        (degenerate 0 2 1 0 (fun j ↦ by fin_cases j <;> rfl))

set_option backward.isDefEq.respectTransparency false in
/-- A prescribed long-Hom class is represented by the image of a literal
triangle of the quasicategory with all three edges fixed. -/
theorem exists_triangle_realizing_coherentRealization_class
    {C : SSet.{u}} [C.Quasicategory] (b : (∂Δ[2] : SSet.{u}) ⟶ C)
    (h : let B := b ≫ topologicalCoherentRealizationAdjunction.unit.app C
      SSet.FundamentalGroupoid.mk (coherentNerveTriangleEndpoint
        (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)) B 1) ⟶
      SSet.FundamentalGroupoid.mk (coherentNerveTriangleEndpoint
        (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)) B 0)) :
    let η := topologicalCoherentRealizationAdjunction.unit.app C
    let B := b ≫ η
    ∃ (s : (Δ[2] : SSet.{u}) ⟶ C) (hs : (boundary 2).ι ≫ s = b),
      FundamentalGroupoid.homMk (coherentNerveTriangleEdge
        (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)) B
        ⟨s ≫ η, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η) hs)⟩) = h := by
  obtain ⟨s, hs, t, ht, H, h₀, h₁, hH⟩ :=
    exists_triangle_with_coherentRealization_representative b h
  refine ⟨s, hs, ?_⟩
  let D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)
  let η := topologicalCoherentRealizationAdjunction.unit.app C
  let s' : NerveFillers (D := D) (b ≫ η) :=
    ⟨s ≫ η, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η) hs)⟩
  exact (coherentNerveTriangleClass_eq_of_prism _ s' t H h₀ h₁ hH
    (fun x y ↦ singularEnrichmentHom_kanComplex _ x y)).trans ht

/-- The tetrahedral extension criterion in the canonical coherent
realization model of a quasicategory, with the entire boundary fixed. -/
theorem exists_tetrahedron_iff_coherentNerveTetrahedronCommutes
    {C : SSet.{u}} [C.Quasicategory] (B : (∂Δ[3] : SSet.{u}) ⟶ C) :
    (∃ s : (Δ[3] : SSet.{u}) ⟶ C, (boundary 3).ι ≫ s = B) ↔
      CoherentNerveTetrahedronCommutes
        (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C))
        (B ≫ topologicalCoherentRealizationAdjunction.unit.app C) := by
  let E := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)
  let B' : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj E :=
    B ≫ topologicalCoherentRealizationAdjunction.unit.app C
  let : (endpointHom B').KanComplex := singularEnrichmentHom_kanComplex _ _ _
  exact (exists_simplex_filling_boundary_iff_coherentRealization_cube B).trans
    (cubeFiller_iff_coherentNerveTetrahedronCommutes B')

end Tetrahedron

section WhiskeringSequence

variable {G : Type v} [Groupoid.{u} G]

/-- The sequence of comparison isomorphisms in HTT Proposition 4.4.5.20,
printed pp. 312–313. Here `R` is whiskering by the endomorphism, and `δ`
is whiskering by its chosen triangle class, with the associator included.
The equality between the two whiskerings of `δ` expresses coherence. -/
theorem exists_whiskering_comparison_sequence (R : G ⥤ G) (δ : R ⟶ R ⋙ R)
    (hδ : ∀ x, δ.app (R.obj x) = R.map (δ.app x))
    (φ : ℕ → G) (α : ∀ n, φ n ⟶ R.obj (φ (n + 1))) :
    ∃ ρ : ∀ n, φ n ⟶ R.obj (φ 0),
      ∀ n, ρ n ≫ δ.app (φ 0) = α n ≫ R.map (ρ (n + 1)) := by
  let Good {x y : G} (β : R.obj x ⟶ R.obj y) : Prop :=
    β ≫ δ.app y = δ.app x ≫ R.map β
  have goodδ (x : G) : Good (x := x) (y := R.obj x) (δ.app x) := by
    dsimp only [Good]
    rw [hδ]
  have goodMap {x y : G} (f : x ⟶ y) : Good (x := x) (y := y) (R.map f) :=
    δ.naturality f
  have goodComp {x y z : G} {a : R.obj x ⟶ R.obj y} {b : R.obj y ⟶ R.obj z}
      (ha : Good (x := x) (y := y) a) (hb : Good (x := y) (y := z) b) :
      Good (x := x) (y := z) (a ≫ b) := by
    dsimp only [Good] at ha hb ⊢
    rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, R.map_comp]
  let β (n : ℕ) : R.obj (φ (n + 1)) ⟶ R.obj (φ 0) :=
    Nat.rec (motive := fun n ↦ R.obj (φ (n + 1)) ⟶ R.obj (φ 0))
      (R.map (α 1 ≫ δ.app (φ 2) ≫ R.map (inv (α 1)) ≫ inv (α 0)))
      (fun n b ↦ δ.app (φ (n + 2)) ≫ R.map (inv (α (n + 1))) ≫ b) n
  have goodβ (n : ℕ) : Good (x := φ (n + 1)) (y := φ 0) (β n) := by
    induction n with
    | zero => exact goodMap _
    | succ n ih => exact goodComp (goodδ _) (goodComp (goodMap _) ih)
  have step (n : ℕ) : β n ≫ δ.app (φ 0) = R.map (α (n + 1)) ≫ R.map (β (n + 1)) := by
    calc
      β n ≫ δ.app (φ 0) =
          R.map (α (n + 1)) ≫ inv (δ.app (φ (n + 2))) ≫ β (n + 1) ≫ δ.app (φ 0) := by
        rw [show β (n + 1) = δ.app (φ (n + 2)) ≫ R.map (inv (α (n + 1))) ≫ β n from rfl]
        simp only [Category.assoc, IsIso.inv_hom_id_assoc, ← R.map_comp_assoc,
          IsIso.hom_inv_id, R.map_id, Category.id_comp]
      _ = R.map (α (n + 1)) ≫ R.map (β (n + 1)) := by
        rw [show β (n + 1) ≫ δ.app (φ 0) =
          δ.app (φ (n + 2)) ≫ R.map (β (n + 1)) from goodβ (n + 1)]
        rw [IsIso.inv_hom_id_assoc]
  refine ⟨fun n ↦ α n ≫ β n, fun n ↦ ?_⟩
  change (α n ≫ β n) ≫ δ.app (φ 0) = α n ≫ R.map (α (n + 1) ≫ β (n + 1))
  rw [Category.assoc, step]
  exact congrArg (α n ≫ ·) (R.map_comp (α (n + 1)) (β (n + 1))).symm

end WhiskeringSequence

private theorem homMk_eqToHom_naturality {M : SSet.{u}} {a b a' b' : M _⦋0⦌}
    (f : Edge a b) (g : Edge a' b') (ha : a = a') (hb : b = b') (h : f.edge = g.edge) :
    SSet.FundamentalGroupoid.homMk f ≫ eqToHom (congrArg SSet.FundamentalGroupoid.mk hb) =
      eqToHom (congrArg SSet.FundamentalGroupoid.mk ha) ≫ SSet.FundamentalGroupoid.homMk g := by
  subst a' b'
  rw [Edge.ext h]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem enrichedCompositionEdge_assoc {w x y z : D}
    {a a' : (w ⟶[SSet.{u}] x) _⦋0⦌} {b b' : (x ⟶[SSet.{u}] y) _⦋0⦌}
    {c c' : (y ⟶[SSet.{u}] z) _⦋0⦌}
    (f : Edge a a') (g : Edge b b') (h : Edge c c') :
    (enrichedCompositionEdge (enrichedCompositionEdge f g) h).edge =
      (enrichedCompositionEdge f (enrichedCompositionEdge g h)).edge :=
  congrArg (fun t ↦ t.app (op ⦋1⦌) ((f.edge, g.edge), h.edge))
    (e_assoc' SSet.{u} w x y z).symm

section GroupoidAction

variable {w x y z : D}
variable [((w ⟶[SSet.{u}] x) : SSet.{u}).KanComplex]
  [((x ⟶[SSet.{u}] y) : SSet.{u}).KanComplex]
  [((y ⟶[SSet.{u}] z) : SSet.{u}).KanComplex]
  [((w ⟶[SSet.{u}] y) : SSet.{u}).KanComplex]
  [((x ⟶[SSet.{u}] z) : SSet.{u}).KanComplex]

set_option backward.isDefEq.respectTransparency false in
/-- The action of enriched composition on mapping groupoids respects the enriched
associator. -/
theorem enrichedGroupoidComp_assoc
    {a a' : (w ⟶[SSet.{u}] x) _⦋0⦌} {b b' : (x ⟶[SSet.{u}] y) _⦋0⦌}
    {c c' : (y ⟶[SSet.{u}] z) _⦋0⦌}
    (f : SSet.FundamentalGroupoid.mk a ⟶ SSet.FundamentalGroupoid.mk a')
    (g : SSet.FundamentalGroupoid.mk b ⟶ SSet.FundamentalGroupoid.mk b')
    (h : SSet.FundamentalGroupoid.mk c ⟶ SSet.FundamentalGroupoid.mk c') :
    (enrichedGroupoidComp w y z).map
        (Prod.mkHom ((enrichedGroupoidComp w x y).map (Prod.mkHom f g)) h) ≫
      eqToHom (congrArg SSet.FundamentalGroupoid.mk (enrichedCompositionVertex_assoc a' b' c')) =
    eqToHom (congrArg SSet.FundamentalGroupoid.mk (enrichedCompositionVertex_assoc a b c)) ≫
      (enrichedGroupoidComp w x z).map
        (Prod.mkHom f ((enrichedGroupoidComp x y z).map (Prod.mkHom g h))) := by
  obtain ⟨f, rfl⟩ := fundamentalGroupoid_homMk_surjective f
  obtain ⟨g, rfl⟩ := fundamentalGroupoid_homMk_surjective g
  obtain ⟨h, rfl⟩ := fundamentalGroupoid_homMk_surjective h
  rw [enrichedGroupoidComp_map_homMk, enrichedGroupoidComp_map_homMk,
    enrichedGroupoidComp_map_homMk, enrichedGroupoidComp_map_homMk]
  exact homMk_eqToHom_naturality _ _ (enrichedCompositionVertex_assoc a b c)
    (enrichedCompositionVertex_assoc a' b' c') (enrichedCompositionEdge_assoc f g h)

end GroupoidAction

section Precomposition

variable {x y : D} [((x ⟶[SSet.{u}] x) : SSet.{u}).KanComplex]
  [((x ⟶[SSet.{u}] y) : SSet.{u}).KanComplex]

local notation "A" => enrichedGroupoidComp x x y
local notation "P" => enrichedGroupoidComp x x x
local notation "pt" => SSet.FundamentalGroupoid.mk
local notation "assocHom" => fun a b c ↦ eqToHom
  (congrArg SSet.FundamentalGroupoid.mk (enrichedCompositionVertex_assoc a b c))

/-- Precomposition by a fixed point of the enriched endomorphism space. -/
def enrichedGroupoidPrecomp (a : (x ⟶[SSet.{u}] x) _⦋0⦌) :
    SSet.FundamentalGroupoid (x ⟶[SSet.{u}] y) ⥤ SSet.FundamentalGroupoid (x ⟶[SSet.{u}] y) where
  obj s := (A).obj (pt a, s)
  map f := (A).map (Prod.mkHom (𝟙 (pt a)) f)
  map_id s := (A).map_id (pt a, s)
  map_comp f g := by
    rw [← (A).map_comp]
    exact congrArg (A).map (Prod.hom_ext (Category.id_comp _).symm rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The path from the original endomorphism to its square gives a natural
transformation from precomposition to its iterate. -/
def enrichedGroupoidPrecompTriangle {a : (x ⟶[SSet.{u}] x) _⦋0⦌}
    (h : pt a ⟶ pt (enrichedEndomorphismComp a a)) :
    enrichedGroupoidPrecomp (y := y) a ⟶
      enrichedGroupoidPrecomp (y := y) a ⋙ enrichedGroupoidPrecomp (y := y) a where
  app s := SSet.FundamentalGroupoid.rec
    (fun b ↦ (A).map (Prod.mkHom h (𝟙 (pt b))) ≫ assocHom a a b) s
  naturality s t f := by
    obtain ⟨b, rfl⟩ := SSet.FundamentalGroupoid.mk_surjective s
    obtain ⟨c, rfl⟩ := SSet.FundamentalGroupoid.mk_surjective t
    change (A).map (Prod.mkHom (𝟙 (pt a)) f) ≫
        (A).map (Prod.mkHom h (𝟙 (pt c))) ≫ assocHom a a c =
      ((A).map (Prod.mkHom h (𝟙 (pt b))) ≫ assocHom a a b) ≫
        (A).map (Prod.mkHom (𝟙 (pt a)) ((A).map (Prod.mkHom (𝟙 (pt a)) f)))
    rw [Category.assoc, ← enrichedGroupoidComp_assoc (𝟙 (pt a)) (𝟙 (pt a)) f]
    rw [← Category.assoc, ← (A).map_comp, ← (A).map_comp_assoc]
    rw [show Prod.mkHom (𝟙 (pt a)) (𝟙 (pt a)) = 𝟙 (pt a, pt a) from rfl, (P).map_id]
    have hp : Prod.mkHom (𝟙 (pt a)) f ≫ Prod.mkHom h (𝟙 (pt c)) =
        Prod.mkHom h (𝟙 (pt b)) ≫ Prod.mkHom (𝟙 (pt (enrichedEndomorphismComp a a))) f := by
      apply Prod.hom_ext
      · exact (Category.id_comp h).trans (Category.comp_id h).symm
      · exact (Category.comp_id f).trans (Category.id_comp f).symm
    exact congrArg (fun j ↦ (A).map j ≫ assocHom a a c) hp


private theorem map_prod_eqToHom {L J K : Type*} [Category* L] [Category* J] [Category* K]
    (F : L × J ⥤ K) {a a' : L} {b b' : J} (h : a = a') (k : b = b') :
    F.map (Prod.mkHom (eqToHom h) (eqToHom k)) =
      eqToHom (congrArg F.obj (Prod.ext h k)) := by
  subst a' b'
  exact F.map_id (a, b)

set_option backward.isDefEq.respectTransparency false in
/-- The two iterated whiskerings of the chosen path agree by its coherence. -/
theorem enrichedGroupoidPrecompTriangle_coherent
    {a : (x ⟶[SSet.{u}] x) _⦋0⦌}
    (h : pt a ⟶ pt (enrichedEndomorphismComp a a))
    (hc : (P).map (Prod.mkHom h (𝟙 (pt a))) ≫ assocHom a a a =
      (P).map (Prod.mkHom (𝟙 (pt a)) h))
    (s : SSet.FundamentalGroupoid (x ⟶[SSet.{u}] y)) :
    let R := enrichedGroupoidPrecomp (y := y) a
    let δ := enrichedGroupoidPrecompTriangle (y := y) h
    δ.app (R.obj s) = R.map (δ.app s) := by
  obtain ⟨b, rfl⟩ := SSet.FundamentalGroupoid.mk_surjective s
  let aa := enrichedEndomorphismComp a a
  let ab := enrichedCompositionVertex a b
  let u₀ := assocHom a a b
  let u₁ := assocHom aa a b
  let u₂ := assocHom a aa b
  let u₃ := assocHom a a ab
  let l := (P).map (Prod.mkHom h (𝟙 (pt a)))
  let r := (P).map (Prod.mkHom (𝟙 (pt a)) h)
  let t := (A).map (Prod.mkHom h (𝟙 (pt b)))
  change (A).map (Prod.mkHom h (𝟙 (pt ab))) ≫ u₃ =
    (A).map (Prod.mkHom (𝟙 (pt a)) (t ≫ u₀))
  have left := enrichedGroupoidComp_assoc h (𝟙 (pt a)) (𝟙 (pt b))
  have right := enrichedGroupoidComp_assoc (𝟙 (pt a)) h (𝟙 (pt b))
  rw [show Prod.mkHom (𝟙 (pt a)) (𝟙 (pt b)) = 𝟙 (pt a, pt b) from rfl,
    (A).map_id] at left
  change (A).map (Prod.mkHom l (𝟙 (pt b))) ≫ u₁ =
    u₀ ≫ (A).map (Prod.mkHom h (𝟙 (pt ab))) at left
  change (A).map (Prod.mkHom r (𝟙 (pt b))) ≫ u₂ =
    u₀ ≫ (A).map (Prod.mkHom (𝟙 (pt a)) t) at right
  have hc' : (A).map (Prod.mkHom l (𝟙 (pt b))) ≫
      (A).map (Prod.mkHom (assocHom a a a) (𝟙 (pt b))) =
      (A).map (Prod.mkHom r (𝟙 (pt b))) := by
    rw [← (A).map_comp]
    exact congrArg (A).map (Prod.hom_ext hc (Category.id_comp _))
  have split : (A).map (Prod.mkHom (𝟙 (pt a)) (t ≫ u₀)) =
      (A).map (Prod.mkHom (𝟙 (pt a)) t) ≫
      (A).map (Prod.mkHom (𝟙 (pt a)) u₀) := by
    rw [← (A).map_comp]
    exact congrArg (A).map (Prod.hom_ext (Category.id_comp _).symm rfl)
  rw [split]
  apply (cancel_epi u₀).mp
  rw [← Category.assoc, ← Category.assoc, ← left, ← right, Category.assoc, Category.assoc,
    ← hc', Category.assoc]
  congr 1
  dsimp only [u₀, u₁, u₂, u₃]
  rw [show (A).map (Prod.mkHom (assocHom a a a) (𝟙 (pt b))) = _ from
      map_prod_eqToHom (A) _ (rfl : pt b = pt b),
    show (A).map (Prod.mkHom (𝟙 (pt a)) (assocHom a a b)) = _ from
      map_prod_eqToHom (A) (rfl : pt a = pt a) _]
  simp only [eqToHom_trans]

end Precomposition

section EnrichedComparison

variable {x y : D} [((x ⟶[SSet.{u}] x) : SSet.{u}).KanComplex]
  [((x ⟶[SSet.{u}] y) : SSet.{u}).KanComplex]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison recurrence in the enriched mapping groupoid, with its
upper two sides written as composition of actual edges. The triangle for the
endomorphism is represented by the prescribed path `h`. -/
theorem exists_enriched_whiskering_comparison_sequence
    {a : (x ⟶[SSet.{u}] x) _⦋0⦌} (h : Edge a (enrichedEndomorphismComp a a))
    (hc : SSet.FundamentalGroupoid.homMk (enrichedEndomorphismEdgeComp h (Edge.id a)) ≫
        eqToHom (congrArg SSet.FundamentalGroupoid.mk (enrichedEndomorphismComp_assoc a a a)) =
      SSet.FundamentalGroupoid.homMk (enrichedEndomorphismEdgeComp (Edge.id a) h))
    (φ : ℕ → (x ⟶[SSet.{u}] y) _⦋0⦌)
    (α : ∀ n, Edge (φ n) (enrichedCompositionVertex a (φ (n + 1)))) :
    ∃ ρ : ∀ n, Edge (φ n) (enrichedCompositionVertex a (φ 0)),
      ∀ n, SSet.FundamentalGroupoid.homMk (α n) ≫
          SSet.FundamentalGroupoid.homMk (enrichedCompositionEdge (Edge.id a) (ρ (n + 1))) =
        SSet.FundamentalGroupoid.homMk (ρ n) ≫
          SSet.FundamentalGroupoid.homMk (enrichedCompositionEdge h (Edge.id (φ 0))) ≫
          eqToHom (congrArg SSet.FundamentalGroupoid.mk (enrichedCompositionVertex_assoc a a (φ 0))) := by
  let R := enrichedGroupoidPrecomp (y := y) a
  let δ := enrichedGroupoidPrecompTriangle (y := y) (SSet.FundamentalGroupoid.homMk h)
  have hδ : ∀ s, δ.app (R.obj s) = R.map (δ.app s) := by
    apply enrichedGroupoidPrecompTriangle_coherent
    rw [← SSet.FundamentalGroupoid.homMk_id a, enrichedGroupoidComp_map_homMk,
      enrichedGroupoidComp_map_homMk]
    exact hc
  obtain ⟨r, hr⟩ := exists_whiskering_comparison_sequence R δ hδ
    (fun n ↦ SSet.FundamentalGroupoid.mk (φ n)) (fun n ↦ SSet.FundamentalGroupoid.homMk (α n))
  choose ρ hρ using fun n ↦ fundamentalGroupoid_homMk_surjective (r n)
  refine ⟨ρ, fun n ↦ ?_⟩
  have hh := (hr n).symm
  change SSet.FundamentalGroupoid.homMk (α n) ≫ (enrichedGroupoidComp x x y).map
      (Prod.mkHom (𝟙 (SSet.FundamentalGroupoid.mk a)) (r (n + 1))) =
    r n ≫ ((enrichedGroupoidComp x x y).map
      (Prod.mkHom (SSet.FundamentalGroupoid.homMk h) (𝟙 (SSet.FundamentalGroupoid.mk (φ 0)))) ≫
        eqToHom (congrArg SSet.FundamentalGroupoid.mk (enrichedCompositionVertex_assoc a a (φ 0)))) at hh
  rw [← hρ (n + 1), ← hρ n, ← SSet.FundamentalGroupoid.homMk_id a,
    ← SSet.FundamentalGroupoid.homMk_id (φ 0), enrichedGroupoidComp_map_homMk,
    enrichedGroupoidComp_map_homMk] at hh
  exact hh

end EnrichedComparison

section PrescribedComparison

open CoherentBoundary RealizedCoherentBoundary CoherentNerveBoundaryFillers

abbrev boundaryObj {m : ℕ} {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[m + 1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (j : Fin (m + 2)) :=
  (boundaryAdjunct b).obj (boundaryVertex m j)

private theorem boundaryFaceObjEq {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (b : (∂Δ[n + 2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D)
    (i : Fin (n + 3)) (j : Fin (n + 2)) :
    (SSet.yonedaEquiv (boundary.ι i ≫ b)).obj (node j) = boundaryObj b (i.succAbove j) :=
  (congrArg (fun F : cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶ D ↦ F.obj (node j))
    (boundaryFace_action b i)).symm.trans (congrArg (boundaryAdjunct b).obj (boundaryFace_obj i j))

set_option backward.isDefEq.respectTransparency false in
private theorem boundaryFaceHom_action {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (b : (∂Δ[n + 2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D)
    (i : Fin (n + 3)) (j k : Fin (n + 2)) :
    boundaryFaceHom i j k ≫ (boundaryAdjunct b).map _ _ =
      (SSet.yonedaEquiv (boundary.ι i ≫ b)).map (node j) (node k) ≫
        eqToHom (congrArg₂ (fun x y : D ↦ x ⟶[SSet.{u}] y)
          (boundaryFaceObjEq b i j) (boundaryFaceObjEq b i k)) := by
  dsimp only [boundaryFaceHom]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((boundaryFace i).map _ _ ≫ ·)
    (map_obj_cast _ (boundaryFace_obj i j) (boundaryFace_obj i k))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  have hh := RealizedCoherentBoundary.map_eq_of_eq (boundaryFace_action b i).symm (node j) (node k)
  exact (congrArg (· ≫ _) hh.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _)))

private abbrev facePoint {m : ℕ} (i : Fin (m + 2)) :
    (Δ[0] : SSet.{u}) ⟶
      (boundaryVertex.{u} m (i.succAbove 0) ⟶[SSet.{u}] boundaryVertex m (i.succAbove (Fin.last m))) :=
  SSet.const (nerveEquiv.symm (endpoint (0 : Fin (m + 1)) (Fin.last m) (Fin.zero_le _))) ≫
    boundaryFaceHom i 0 (Fin.last m)

private def boundaryTriangleEndpointMap (j : Fin 2) :
    (Δ[0] : SSet.{u}) ⟶ (boundaryVertex 1 0 ⟶[SSet.{u}] boundaryVertex 1 2) :=
  if j = 1 then facePoint 1
  else lift (facePoint 2) (facePoint 0) ≫ eComp SSet.{u}
    (boundaryVertex 1 0) (boundaryVertex 1 1) (boundaryVertex 1 2)

set_option backward.isDefEq.respectTransparency false in
private theorem boundaryTriangleEndpointMap_chart (j : Fin 2) :
    boundaryTriangleEndpointMap.{u} j ≫ chartHom 0 2 ≫ (endpointCubeIso 1).hom =
      stdSimplex.δ j ≫ simplicialIntervalCubeIso.hom := by
  have fp (i : Fin 3) :
      facePoint.{u} i ≫ chartHom (i.succAbove 0) (i.succAbove 1) =
        SSet.const (nerveEquiv.symm (endpoint (i.succAbove 0) (i.succAbove 1)
          ((i.succAboveOrderEmb.monotone) (by decide)))) := by
    unfold facePoint
    rw [Category.assoc]
    change SSet.const _ ≫ (boundaryFaceHom i 0 1 ≫ _) = _
    rw [boundaryFaceHom_chart, SSet.const_comp]
    apply congrArg SSet.const
    erw [nerveMap_app_mk₀]
    exact congrArg ComposableArrows.mk₀ (endpoint_map (SimplexCategory.δ i).toOrderHom 0 1 (by decide))
  have h (i : Fin 2) : SSet.yonedaEquiv (boundaryTriangleEndpointMap.{u} i ≫ chartHom 0 2) =
      nerveEquiv.symm (if i = 1 then endpoint (0 : Fin 3) 2 (by decide)
        else spine (0 : Fin 3) 1 2 (by decide) (by decide)) := by
    fin_cases i
    · change SSet.yonedaEquiv ((lift (facePoint 2) (facePoint 0) ≫
          eComp SSet.{u} (boundaryVertex 1 0) (boundaryVertex 1 1) (boundaryVertex 1 2)) ≫
          chartHom 0 2) = _
      rw [Category.assoc, chartHom_comp (i := (0 : Fin 3)) (j := 1) (k := 2)]
      rw [show facePoint (2 : Fin 3) ≫ chartHom (m := 1) 0 1 = _ from fp 2,
        show facePoint (0 : Fin 3) ≫ chartHom (m := 1) 1 2 = _ from fp 0,
        lift_const, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
    · change SSet.yonedaEquiv (facePoint (1 : Fin 3) ≫ chartHom 0 2) = _
      rw [show facePoint (1 : Fin 3) ≫ chartHom (m := 1) 0 2 = _ from fp 1, SSet.yonedaEquiv_const]
      rfl
  have hw : boundaryTriangleEndpointMap.{u} j ≫ chartHom 0 2 = stdSimplex.δ j ≫ trianglePath := by
    apply SSet.yonedaEquiv.injective
    rw [h, stdSimplex.yonedaEquiv_δ_comp, trianglePath, Equiv.apply_symm_apply]
    let f := fromEndpoint (by decide) (spine (0 : Fin 3) 1 2 (by decide) (by decide))
    fin_cases j
    · exact (nerve.edgeMk f).tgt_eq.symm
    · exact (nerve.edgeMk f).src_eq.symm
  rw [← Category.assoc, hw, Category.assoc, trianglePath_cube]

set_option backward.isDefEq.respectTransparency false in
private theorem boundaryTriangleEndpointMap_eq (j : Fin 2) :
    boundaryTriangleEndpointMap.{u} j ≫ (boundaryHomIso 1).hom =
      boundary.ι j ≫ simplicialIntervalCubeBoundaryIso.hom := by
  apply (cancel_mono (simplicialCubeBoundary 1).ι).1
  rw [Category.assoc, ← chartHom_endpoint, Category.assoc, simplicialIntervalCubeBoundaryIso_ι,
    boundary.ι_ι_assoc]
  exact boundaryTriangleEndpointMap_chart j

private def triangleBoundaryEdgePoint {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 3) :
    (boundaryObj b (i.succAbove 0) ⟶[SSet.{u}] boundaryObj b (i.succAbove 1)) _⦋0⦌ :=
  SSet.yonedaEquiv (facePoint i ≫ (boundaryAdjunct b).map _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem coherentNerveTriangleEndpoint_eq {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (j : Fin 2) :
    coherentNerveTriangleEndpoint b j = if j = 1 then triangleBoundaryEdgePoint b 1
      else enrichedCompositionVertex (triangleBoundaryEdgePoint b 2) (triangleBoundaryEdgePoint b 0) := by
  unfold coherentNerveTriangleEndpoint endpointBoundaryMap
  rw [← Category.assoc (boundary.ι j), ← boundaryTriangleEndpointMap_eq,
    Category.assoc, Iso.hom_inv_id_assoc]
  fin_cases j
  · change SSet.yonedaEquiv ((lift (facePoint 2) (facePoint 0) ≫
        eComp SSet.{u} (boundaryVertex 1 0) (boundaryVertex 1 1) (boundaryVertex 1 2)) ≫
        (boundaryAdjunct b).map _ _) = _
    rw [Category.assoc, (boundaryAdjunct b).map_comp, lift_map_assoc]
    rfl
  · rfl

private def coherentNerveMorphismPoint {D : SmallSimplicialCategory.{u}} {x y : D}
    (e : (simplicialNerveFunctor.obj D) _⦋1⦌)
    (h₀ : e.obj (node 0) = x) (h₁ : e.obj (node 1) = y) :
    (x ⟶[SSet.{u}] y) _⦋0⦌ :=
  (e.map (node 0) (node 1) ≫ eqToHom
    (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) h₀ h₁)).app (op ⦋0⦌)
    (nerveEquiv.symm (endpoint (0 : Fin 2) 1 (by decide)))

/-- The mapping-space point represented by a coherent-nerve edge with prescribed endpoints. -/
@[no_expose] def coherentNerveEdgePoint {D : SmallSimplicialCategory.{u}} {x y : D}
    (e : (simplicialNerveFunctor.obj D) _⦋1⦌)
    (h₀ : e.obj ⟨ULift.up 0⟩ = x) (h₁ : e.obj ⟨ULift.up 1⟩ = y) :
    (x ⟶[SSet.{u}] y) _⦋0⦌ :=
  (e.map ⟨ULift.up 0⟩ ⟨ULift.up 1⟩ ≫ eqToHom
    (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) h₀ h₁)).app (op ⦋0⦌)
    (nerveEquiv.symm (thickeningEndpointPath _ _ (by decide)))

private theorem coherentNerveEdgePoint_eq {D : SmallSimplicialCategory.{u}} {x y : D}
    (e : (simplicialNerveFunctor.obj D) _⦋1⦌)
    (h₀ : e.obj (node 0) = x) (h₁ : e.obj (node 1) = y) :
    coherentNerveEdgePoint e h₀ h₁ = coherentNerveMorphismPoint e h₀ h₁ := by
  unfold coherentNerveEdgePoint coherentNerveMorphismPoint
  congr 2

set_option linter.style.haveILetI false in
/-- The public edge point agrees with the standard coherent-nerve edge equivalence. -/
theorem coherentNerveEdgePoint_eq_coherentNerveEdgeEquiv
    {D : SmallSimplicialCategory.{u}} {x y : D}
    (e : (simplicialNerveFunctor.obj D) _⦋1⦌)
    (h₀ : e.obj ⟨ULift.up 0⟩ = x) (h₁ : e.obj ⟨ULift.up 1⟩ = y) :
    coherentNerveEdgePoint e h₀ h₁ =
      coherentNerveEdgeEquiv x y ⟨SSet.yonedaEquiv.symm e,
        (coherentNerveEdge_source (SSet.yonedaEquiv.symm e)).trans h₀,
        (coherentNerveEdge_target (SSet.yonedaEquiv.symm e)).trans h₁⟩ := by
  let ce : CoherentNerveEdge x y := ⟨SSet.yonedaEquiv.symm e,
    (coherentNerveEdge_source (SSet.yonedaEquiv.symm e)).trans h₀,
    (coherentNerveEdge_target (SSet.yonedaEquiv.symm e)).trans h₁⟩
  let F : (coherentIntervalSource ⟶[SSet.{u}] coherentIntervalTarget) ⟶
      (x ⟶[SSet.{u}] y) := RightMappingComparison.homMap e h₀ h₁
  let q : 𝟙_ SSet.{u} ⟶ (coherentIntervalSource ⟶[SSet.{u}] coherentIntervalTarget) :=
    coherentIntervalPathIso.hom
  have h : coherentNerveEdgeEquiv x y ce = SSet.unitHomEquiv _ (q ≫ F) := by
    rw [coherentNerveEdgeEquiv_apply]
    dsimp [q, F, ce]
    simp only [SSet.yonedaEquiv.apply_symm_apply]
  change coherentNerveEdgePoint e h₀ h₁ = coherentNerveEdgeEquiv x y ce
  rw [h]
  change F.app (op ⦋0⦌) (nerveEquiv.symm (thickeningEndpointPath _ _ (by decide))) =
    SSet.unitHomEquiv _ (q ≫ F)
  change F.app (op ⦋0⦌) (nerveEquiv.symm (thickeningEndpointPath _ _ (by decide))) =
    (q ≫ F).app (op ⦋0⦌) PUnit.unit
  rw [NatTrans.comp_app]
  letI : Subsingleton (SimplicialThickening.Path coherentIntervalSource.as coherentIntervalTarget.as) :=
    SimplicialThickening.Path.subsingleton_of_forall_not_lt fun ⟨i⟩ h₀ h₁ ↦ by
      exact (show ∀ i : Fin 2, 0 < i → ¬ i < 1 by decide) i h₀ h₁
  have hq : (SSet.unitHomEquiv _).symm
      (nerveEquiv.symm (thickeningEndpointPath _ _ (by decide))) = q :=
    SimplicialThickening.hom_ext_of_subsingleton _ _
  change F.app (op ⦋0⦌) (nerveEquiv.symm (thickeningEndpointPath _ _ (by decide))) =
    F.app (op ⦋0⦌) (q.app (op ⦋0⦌) PUnit.unit)
  rw [← hq]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem triangleBoundaryEdgePoint_eq {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 3) :
    triangleBoundaryEdgePoint b i =
      coherentNerveMorphismPoint (SSet.yonedaEquiv (boundary.ι i ≫ b))
        (boundaryFaceObjEq b i 0) (boundaryFaceObjEq b i 1) := by
  unfold triangleBoundaryEdgePoint coherentNerveMorphismPoint facePoint
  rw [Category.assoc, boundaryFaceHom_action, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem tetrahedron_whiskering_at_vertices
    {C : SSet.{u}} [C.Quasicategory] (B : (∂Δ[3] : SSet.{u}) ⟶ C) :
    let D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)
    let B' : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D := B ≫ topologicalCoherentRealizationAdjunction.unit.app C
    ∀ (V : Fin 4 → D) (hV : ∀ i, tetraVertex B' i = V i),
      let M (i j : Fin 4) := V i ⟶[SSet.{u}] V j
      let moved (i j : Fin 4) :=
        eqToHom (congrArg₂ (fun x y : D ↦ x ⟶[SSet.{u}] y) (hV i) (hV j))
      ∀ (a : (M 0 1) _⦋0⦌) (b : (M 1 2) _⦋0⦌) (c : (M 2 3) _⦋0⦌)
        (d : (M 0 2) _⦋0⦌) (e : (M 1 3) _⦋0⦌) (f : (M 0 3) _⦋0⦌)
        (τ₀ : Edge e (enrichedCompositionVertex b c))
        (τ₁ : Edge f (enrichedCompositionVertex d c))
        (τ₂ : Edge f (enrichedCompositionVertex a e))
        (τ₃ : Edge d (enrichedCompositionVertex a b)),
        coherentNerveTetrahedronSide B' 1 0 ≫ moved 0 3 = SSet.yonedaEquiv.symm τ₂.edge →
        coherentNerveTetrahedronSide B' 0 1 ≫ moved 0 3 =
          SSet.yonedaEquiv.symm (enrichedCompositionEdge (Edge.id a) τ₀).edge →
        coherentNerveTetrahedronSide B' 0 0 ≫ moved 0 3 = SSet.yonedaEquiv.symm τ₁.edge →
        coherentNerveTetrahedronSide B' 1 1 ≫ moved 0 3 =
          SSet.yonedaEquiv.symm (enrichedCompositionEdge τ₃ (Edge.id c)).edge →
        ((∃ s : (Δ[3] : SSet.{u}) ⟶ C, (boundary 3).ι ≫ s = B) ↔
          SSet.FundamentalGroupoid.homMk τ₂ ≫
            SSet.FundamentalGroupoid.homMk (enrichedCompositionEdge (Edge.id a) τ₀) =
          SSet.FundamentalGroupoid.homMk τ₁ ≫
            SSet.FundamentalGroupoid.homMk (enrichedCompositionEdge τ₃ (Edge.id c)) ≫
            eqToHom (congrArg SSet.FundamentalGroupoid.mk (enrichedCompositionVertex_assoc a b c))) := by
  intro D B' V hV
  have hV' : V = tetraVertex B' := (funext hV).symm
  subst V
  intro M moved a b c d e f τ₀ τ₁ τ₂ τ₃ h₂ h₀ h₁ h₃
  have hm : moved 0 3 = 𝟙 (endpointHom B') := rfl
  rw [hm, Category.comp_id] at h₂ h₀ h₁ h₃
  exact exists_tetrahedron_iff_whiskering B a b c d e f τ₀ τ₁ τ₂ τ₃ h₂ h₀ h₁ h₃

private theorem coherentNerveMorphismPoint_transport {D : SmallSimplicialCategory.{u}}
    {s t : (simplicialNerveFunctor.obj D) _⦋1⦌} (he : s = t)
    {x y x' y' : D} (h₀ : s.obj (node 0) = x) (h₁ : s.obj (node 1) = y)
    (h₀' : t.obj (node 0) = x') (h₁' : t.obj (node 1) = y')
    (hx : x = x') (hy : y = y') :
    (eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hx hy)).app (op ⦋0⦌)
        (coherentNerveMorphismPoint s h₀ h₁) =
      coherentNerveMorphismPoint t h₀' h₁' := by
  subst t x' y'
  rfl

private theorem realization_morphism_obj {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y)
    (j : Fin 2) :
    ((topologicalCoherentRealizationAdjunction.unit.app C).app (op ⦋1⦌) e.edge).obj
      (node j) = coherentRealizationMappingObject (if j = 0 then x else y) := by
  let η := topologicalCoherentRealizationAdjunction.unit.app C
  have face (d : Fin 2) :
      ((topologicalNerve (topologicalCoherentRealization.obj C)).δ d
        (η.app (op ⦋1⦌) e.edge)).obj (node 0) =
      (η.app (op ⦋0⦌) (C.δ d e.edge)).obj (node 0) :=
    congrArg (fun v : (topologicalNerve (topologicalCoherentRealization.obj C)) _⦋0⦌ ↦ v.obj (node 0))
      (η.naturality_apply (SimplexCategory.δ d).op e.edge).symm
  fin_cases j
  · exact (face 1).trans (congrArg coherentRealizationMappingObject e.src_eq)
  · exact (face 0).trans (congrArg coherentRealizationMappingObject e.tgt_eq)

/-- The vertex of a mapping space in the canonical model represented by a
literal edge. -/
@[no_expose] def coherentRealizationMorphismPoint {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) :
    (coherentRealizationMappingObject x ⟶[SSet.{u}] coherentRealizationMappingObject y) _⦋0⦌ :=
  coherentNerveMorphismPoint (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C))
    ((topologicalCoherentRealizationAdjunction.unit.app C).app (op ⦋1⦌) e.edge)
    (realization_morphism_obj e 0) (realization_morphism_obj e 1)

set_option backward.isDefEq.respectTransparency false in
theorem coherentRealizationMorphismPoint_loop {C : SSet.{u}} {x : C _⦋0⦌} (e : Edge x x) :
    coherentRealizationMorphismPoint e = coherentRealizationEndomorphismPoint e := by
  unfold coherentRealizationMorphismPoint coherentRealizationEndomorphismPoint
    coherentNerveMorphismPoint coherentNerveEndomorphismPoint
  have help {D : SmallSimplicialCategory.{u}} {w x y z : D} {Q : SSet.{u}}
      (hx : w = x) (hy : y = z) (f : Q ⟶ (w ⟶[SSet.{u}] y)) :
      f ≫ eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hx hy) =
        hx ▸ hy ▸ f := by
    subst x z
    exact Category.comp_id f
  rw [help]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem realization_boundary_obj {C : SSet.{u}} {m : ℕ}
    (b : (∂Δ[m + 1] : SSet.{u}) ⟶ C) (j : Fin (m + 2))
    {x : C _⦋0⦌} (hx : b.app (op ⦋0⦌) (boundaryPoint m j) = x) :
    boundaryObj (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C))
      (b ≫ topologicalCoherentRealizationAdjunction.unit.app C) j =
      coherentRealizationMappingObject x := by
  let D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)
  let B : (∂Δ[m + 1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D :=
    b ≫ topologicalCoherentRealizationAdjunction.unit.app C
  change boundaryObj B j = _
  exact (boundaryAdjunct_obj (D := D) B j).trans
    (congrArg (coherentRealizationMappingObject (C := C)) hx)

set_option backward.isDefEq.respectTransparency false in
private theorem realization_triangle_edge_point {C : SSet.{u}} (b : (∂Δ[2] : SSet.{u}) ⟶ C) :
    let D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)
    let η := topologicalCoherentRealizationAdjunction.unit.app C
    let B : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D := b ≫ η
    ∀ (i : Fin 3) {x y : C _⦋0⦌} (e : Edge x y)
        (_he : boundary.ι i ≫ b = SSet.yonedaEquiv.symm e.edge)
        (hx : boundaryObj B (i.succAbove 0) = coherentRealizationMappingObject x)
        (hy : boundaryObj B (i.succAbove 1) = coherentRealizationMappingObject y),
      (eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hx hy)).app (op ⦋0⦌)
          (triangleBoundaryEdgePoint B i) =
        coherentRealizationMorphismPoint e := by
  intro D η B i x y e he hx hy
  rw [triangleBoundaryEdgePoint_eq]
  have h : boundary.ι i ≫ B = SSet.yonedaEquiv.symm e.edge ≫ η := by
    rw [show B = b ≫ η from rfl, ← Category.assoc, he]
  have h' : SSet.yonedaEquiv (boundary.ι i ≫ B) = η.app (op ⦋1⦌) e.edge := by
    rw [h, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  exact coherentNerveMorphismPoint_transport (D := D) h' _ _ _ _ hx hy

private theorem boundaryFaceVertex {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (boundary.ι.{u} i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
      boundaryPoint n (i.succAbove j) := by
  apply Subtype.ext
  apply stdSimplex.ext
  intro k
  have hk : k = 0 := Fin.eq_zero k
  subst k
  change i.succAbove ((stdSimplex.obj₀Equiv.symm j : (Δ[n] : SSet.{u}) _⦋0⦌) 0) =
    (stdSimplex.obj₀Equiv.symm (i.succAbove j) : (Δ[n + 1] : SSet.{u}) _⦋0⦌) 0
  rfl

/-- A boundary-object identification of a tetrahedron face identifies the corresponding
tetrahedron vertex. -/
theorem tetraVertex_eq_of_boundaryObj_face {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4) (l : Fin 3)
    {C : D} (h : boundaryObj ((boundary 2).ι ≫ boundary.ι i ≫ B) l = C) :
    tetraVertex B (i.succAbove l) = C := by
  have hb : boundaryObj ((boundary 2).ι ≫ boundary.ι i ≫ B) l = boundaryObj B (i.succAbove l) := by
    rw [boundaryObj, boundaryObj, boundaryAdjunct_obj, boundaryAdjunct_obj]
    rw [← Category.assoc]
    simp only [NatTrans.comp_app_apply]
    rw [show (boundary 2).ι.app (op ⦋0⦌) (boundaryPoint 1 l) =
      stdSimplex.obj₀Equiv.symm l from rfl, ← boundaryFaceVertex i l]
  have hface : boundaryObj ((boundary 2).ι ≫ boundary.ι i ≫ B) l = tetraVertex B (i.succAbove l) :=
    hb.trans ((boundaryFaceObjEq B i l).symm.trans (tetraFaceObjEq B i l))
  exact hface.symm.trans h
/-- Equal triangular faces of two tetrahedral boundaries identify the corresponding vertices. -/
theorem tetraVertex_eq_of_face_eq {D : SmallSimplicialCategory.{u}}
    (B B' : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4) (l : Fin 3)
    (h : boundary.ι i ≫ B = boundary.ι i ≫ B') :
    tetraVertex B (i.succAbove l) = tetraVertex B' (i.succAbove l) := by
  have hb : boundaryObj ((boundary 2).ι ≫ boundary.ι i ≫ B) l =
      boundaryObj ((boundary 2).ι ≫ boundary.ι i ≫ B') l :=
    congrArg (fun f => boundaryObj ((boundary 2).ι ≫ f) l) h
  exact (tetraVertex_eq_of_boundaryObj_face B i l (by rfl)).trans
    (hb.trans (tetraVertex_eq_of_boundaryObj_face B' i l (by rfl)).symm)

private theorem edge_map_vertex {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) (j : Fin 2) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
      if j = 0 then x else y := by
  fin_cases j
  · change (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x
    rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_one_eq_const,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact e.src_eq
  · change (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y
    rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 1),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_zero_eq_const,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact e.tgt_eq

private theorem triangleBoundary_vertex {C : SSet.{u}} (b : (∂Δ[2] : SSet.{u}) ⟶ C)
    {x y z : C _⦋0⦌} (e₀₁ : Edge x y) (e₁₂ : Edge y z)
    (h₂ : boundary.ι 2 ≫ b = SSet.yonedaEquiv.symm e₀₁.edge)
    (h₀ : boundary.ι 0 ≫ b = SSet.yonedaEquiv.symm e₁₂.edge) :
    ∀ (j : Fin 3), b.app (op ⦋0⦌) (boundaryPoint 1 j) = ![x,y,z] j := by
  have hf (i : Fin 3) {v w : C _⦋0⦌} (e : Edge v w)
      (he : boundary.ι i ≫ b = SSet.yonedaEquiv.symm e.edge) (k : Fin 2) :
      b.app (op ⦋0⦌) (boundaryPoint 1 (i.succAbove k)) = if k = 0 then v else w := by
    rw [← boundaryFaceVertex i k]
    exact (congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ C ↦
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k)) he).trans (edge_map_vertex e k)
  intro j
  fin_cases j
  · exact hf 2 e₀₁ h₂ 0
  · exact hf 2 e₀₁ h₂ 1
  · exact hf 0 e₁₂ h₀ 1

private theorem transported_enrichedCompositionVertex {D : SmallSimplicialCategory.{u}}
    {x y z x' y' z' : D} (hx : x = x') (hy : y = y') (hz : z = z')
    (a : (x ⟶[SSet.{u}] y) _⦋0⦌) (b : (y ⟶[SSet.{u}] z) _⦋0⦌) :
    (eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hx hz)).app (op ⦋0⦌)
        (enrichedCompositionVertex a b) =
      enrichedCompositionVertex
        ((eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hx hy)).app (op ⦋0⦌) a)
        ((eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hy hz)).app (op ⦋0⦌) b) := by
  subst x' y' z'
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem realization_triangle_endpoints {C : SSet.{u}} (b : (∂Δ[2] : SSet.{u}) ⟶ C) :
    let D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)
    let B : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D :=
      b ≫ topologicalCoherentRealizationAdjunction.unit.app C
    ∀ {x y z : C _⦋0⦌} (e₀₁ : Edge x y) (e₁₂ : Edge y z) (e₀₂ : Edge x z),
      boundary.ι 2 ≫ b = SSet.yonedaEquiv.symm e₀₁.edge →
      boundary.ι 0 ≫ b = SSet.yonedaEquiv.symm e₁₂.edge →
      boundary.ι 1 ≫ b = SSet.yonedaEquiv.symm e₀₂.edge →
      ∀ (hx : boundaryObj B 0 = coherentRealizationMappingObject x)
        (_hy : boundaryObj B 1 = coherentRealizationMappingObject y)
        (hz : boundaryObj B 2 = coherentRealizationMappingObject z),
        let carryHom : endpointHom B ⟶
            (coherentRealizationMappingObject x ⟶[SSet.{u}] coherentRealizationMappingObject z) :=
          eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hx hz)
        carryHom.app (op ⦋0⦌) (coherentNerveTriangleEndpoint B 1) =
          coherentRealizationMorphismPoint e₀₂ ∧
        carryHom.app (op ⦋0⦌) (coherentNerveTriangleEndpoint B 0) =
          enrichedCompositionVertex (coherentRealizationMorphismPoint e₀₁)
            (coherentRealizationMorphismPoint e₁₂) := by
  intro D B x y z e₀₁ e₁₂ e₀₂ h₂ h₀ h₁ hx hy hz carryHom
  have hDirect := realization_triangle_edge_point b 1 e₀₂ h₁ hx hz
  have hFirst := realization_triangle_edge_point b 2 e₀₁ h₂ hx hy
  have hLast := realization_triangle_edge_point b 0 e₁₂ h₀ hy hz
  constructor
  · simp only [coherentNerveTriangleEndpoint_eq, ite_true]
    exact hDirect
  · simp only [coherentNerveTriangleEndpoint_eq, show (0 : Fin 2) ≠ 1 by decide, ite_false]
    exact (transported_enrichedCompositionVertex hx hy hz _ _).trans
      (congrArg₂ enrichedCompositionVertex hFirst hLast)

def edgeMapAt {M N : SSet.{u}} {a b : M _⦋0⦌} (e : Edge a b) (f : M ⟶ N)
    {x y : N _⦋0⦌} (hx : f.app (op ⦋0⦌) a = x) (hy : f.app (op ⦋0⦌) b = y) : Edge x y :=
  ⟨(e.map f).edge, (e.map f).src_eq.trans hx, (e.map f).tgt_eq.trans hy⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_triangle_realizing_class_at {C : SSet.{u}} [C.Quasicategory]
    (b : (∂Δ[2] : SSet.{u}) ⟶ C) :
    let D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)
    let η := topologicalCoherentRealizationAdjunction.unit.app C
    let B : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D := b ≫ η
    ∀ {M : SSet.{u}} (hM : endpointHom B = M) {a c : M _⦋0⦌}
      (ha : (eqToHom hM).app (op ⦋0⦌) (coherentNerveTriangleEndpoint B 1) = a)
      (hc : (eqToHom hM).app (op ⦋0⦌) (coherentNerveTriangleEndpoint B 0) = c)
      (h : SSet.FundamentalGroupoid.mk a ⟶ SSet.FundamentalGroupoid.mk c),
      ∃ (s : (Δ[2] : SSet.{u}) ⟶ C) (hs : (boundary 2).ι ≫ s = b),
        SSet.FundamentalGroupoid.homMk (edgeMapAt (coherentNerveTriangleEdge B
          ⟨s ≫ η, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η) hs)⟩)
          (eqToHom hM) ha hc) = h := by
  intro D η B M hM a c ha hc h
  subst M
  change coherentNerveTriangleEndpoint B 1 = a at ha
  change coherentNerveTriangleEndpoint B 0 = c at hc
  subst a c
  exact exists_triangle_realizing_coherentRealization_class b h

private theorem lift_enrichedCompositionEdge {D : SmallSimplicialCategory.{u}}
    {x y z : D} {a a' : (x ⟶[SSet.{u}] y) _⦋0⦌} {b b' : (y ⟶[SSet.{u}] z) _⦋0⦌}
    (f : Edge a a') (g : Edge b b') :
    lift (SSet.yonedaEquiv.symm f.edge) (SSet.yonedaEquiv.symm g.edge) ≫ eComp SSet.{u} x y z =
      SSet.yonedaEquiv.symm (enrichedCompositionEdge f g).edge := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change _ = (eComp SSet.{u} x y z).app (op ⦋1⦌) (f.edge, g.edge)
  rw [SSet.yonedaEquiv_comp]
  congr 1
  apply Prod.ext
  · exact SSet.yonedaEquiv.apply_symm_apply f.edge
  · exact SSet.yonedaEquiv.apply_symm_apply g.edge

set_option backward.isDefEq.respectTransparency false in
theorem tetraTrianglePath_to_edge_at {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4)
    {b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D}
    (t : NerveFillers b) (ht : boundary.ι i ≫ B = t.val)
    {x y : D} (hx : tetraVertex B (i.succAbove 0) = x) (hy : tetraVertex B (i.succAbove 2) = y)
    (hm : endpointHom b = (x ⟶[SSet.{u}] y))
    {a c : (x ⟶[SSet.{u}] y) _⦋0⦌}
    (ha : (eqToHom hm).app (op ⦋0⦌) (coherentNerveTriangleEndpoint b 1) = a)
    (hc : (eqToHom hm).app (op ⦋0⦌) (coherentNerveTriangleEndpoint b 0) = c) :
    tetraTrianglePath B i ≫
        eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hx hy) =
      SSet.yonedaEquiv.symm (edgeMapAt (coherentNerveTriangleEdge b t) (eqToHom hm) ha hc).edge := by
  obtain ⟨k, hk⟩ := tetraTrianglePath_to_edge B i t ht
  rw [show congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hx hy = k.trans hm from Subsingleton.elim ..,
    ← eqToHom_trans k hm, ← Category.assoc, hk, SSet.yonedaEquiv_symm_comp]
  rfl

private structure PrescribedTriangleBoundary {C : SSet.{u}} {x y z : C _⦋0⦌}
    (e₀₁ : Edge x y) (e₁₂ : Edge y z) (e₀₂ : Edge x z) where
  map : (∂Δ[2] : SSet.{u}) ⟶ C
  first : boundary.ι 2 ≫ map = SSet.yonedaEquiv.symm e₀₁.edge
  last : boundary.ι 0 ≫ map = SSet.yonedaEquiv.symm e₁₂.edge
  long : boundary.ι 1 ≫ map = SSet.yonedaEquiv.symm e₀₂.edge

namespace PrescribedTriangleBoundary

variable {C : SSet.{u}} {x y z : C _⦋0⦌}
  {e₀₁ : Edge x y} {e₁₂ : Edge y z} {e₀₂ : Edge x z}

private abbrev Model (C : SSet.{u}) : SmallSimplicialCategory.{u} := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)

set_option backward.isDefEq.respectTransparency false in
private abbrev realizationMap (b : PrescribedTriangleBoundary e₀₁ e₁₂ e₀₂) :
    (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj (Model C) :=
  b.map ≫ topologicalCoherentRealizationAdjunction.unit.app C

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem vertex (b : PrescribedTriangleBoundary e₀₁ e₁₂ e₀₂) (i : Fin 3) : boundaryObj (D := Model C) b.realizationMap i =
    coherentRealizationMappingObject (![x, y, z] i) :=
  realization_boundary_obj b.map i (triangleBoundary_vertex b.map e₀₁ e₁₂ b.first b.last i)

private theorem hom_eq (b : PrescribedTriangleBoundary e₀₁ e₁₂ e₀₂) : endpointHom (D := Model C) b.realizationMap =
    (coherentRealizationMappingObject x ⟶[SSet.{u}] coherentRealizationMappingObject z) :=
  congrArg₂ (fun v w : Model C ↦ v ⟶[SSet.{u}] w) (b.vertex 0) (b.vertex 2)

private theorem endpoints (b : PrescribedTriangleBoundary e₀₁ e₁₂ e₀₂) :
    (eqToHom b.hom_eq).app (op ⦋0⦌) (coherentNerveTriangleEndpoint (D := Model C) b.realizationMap 1) =
        coherentRealizationMorphismPoint e₀₂ ∧
      (eqToHom b.hom_eq).app (op ⦋0⦌) (coherentNerveTriangleEndpoint (D := Model C) b.realizationMap 0) =
        enrichedCompositionVertex (coherentRealizationMorphismPoint e₀₁)
          (coherentRealizationMorphismPoint e₁₂) :=
  realization_triangle_endpoints b.map e₀₁ e₁₂ e₀₂ b.first b.last b.long
    (b.vertex 0) (b.vertex 1) (b.vertex 2)

private abbrev Fillers (b : PrescribedTriangleBoundary e₀₁ e₁₂ e₀₂) := {t : (Δ[2] : SSet.{u}) ⟶ C // (boundary 2).ι ≫ t = b.map}

private def realizationFiller (b : PrescribedTriangleBoundary e₀₁ e₁₂ e₀₂) (t : b.Fillers) : NerveFillers (D := Model C) b.realizationMap :=
  let η := topologicalCoherentRealizationAdjunction.unit.app C
  ⟨t.val ≫ η, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η) t.property)⟩

private def edge (b : PrescribedTriangleBoundary e₀₁ e₁₂ e₀₂) (t : b.Fillers) :
    Edge (coherentRealizationMorphismPoint e₀₂)
      (enrichedCompositionVertex (coherentRealizationMorphismPoint e₀₁)
        (coherentRealizationMorphismPoint e₁₂)) :=
  edgeMapAt (coherentNerveTriangleEdge (D := Model C) b.realizationMap (b.realizationFiller t))
    (eqToHom b.hom_eq) b.endpoints.1 b.endpoints.2

private theorem exists_filler (b : PrescribedTriangleBoundary e₀₁ e₁₂ e₀₂) [C.Quasicategory]
    (h : SSet.FundamentalGroupoid.mk (coherentRealizationMorphismPoint e₀₂) ⟶
      SSet.FundamentalGroupoid.mk (enrichedCompositionVertex (coherentRealizationMorphismPoint e₀₁)
        (coherentRealizationMorphismPoint e₁₂))) :
    ∃ t : b.Fillers, SSet.FundamentalGroupoid.homMk (b.edge t) = h := by
  obtain ⟨s, hs, hh⟩ :=
    exists_triangle_realizing_class_at b.map b.hom_eq b.endpoints.1 b.endpoints.2 h
  exact ⟨⟨s, hs⟩, hh⟩

private theorem face (b : PrescribedTriangleBoundary e₀₁ e₁₂ e₀₂) (t : b.Fillers) (i : Fin 3) :
    stdSimplex.δ i ≫ t.val = boundary.ι i ≫ b.map := by
  rw [← boundary.ι_ι_assoc, t.property]

private def ofTriangle (t : (Δ[2] : SSet.{u}) ⟶ C)
    (h₂ : stdSimplex.δ (2 : Fin 3) ≫ t = SSet.yonedaEquiv.symm e₀₁.edge)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ t = SSet.yonedaEquiv.symm e₁₂.edge)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ t = SSet.yonedaEquiv.symm e₀₂.edge) :
    PrescribedTriangleBoundary e₀₁ e₁₂ e₀₂ :=
  ⟨(boundary 2).ι ≫ t, (boundary.ι_ι_assoc _ _).trans h₂, (boundary.ι_ι_assoc _ _).trans h₀,
    (boundary.ι_ι_assoc _ _).trans h₁⟩

end PrescribedTriangleBoundary

set_option backward.isDefEq.respectTransparency false in
private theorem tetraFaceEdge_const_at {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4) (j : Fin 3)
    {x y : D} (hx : tetraVertex B (i.succAbove (j.succAbove 0)) = x)
    (hy : tetraVertex B (i.succAbove (j.succAbove 1)) = y)
    (p : (simplicialNerveFunctor.obj D) _⦋1⦌)
    (hp : SSet.yonedaEquiv (stdSimplex.δ j ≫ boundary.ι i ≫ B) = p)
    (hs : p.obj (node 0) = x) (ht : p.obj (node 1) = y) :
    (edgePath (j.succAbove 0) (j.succAbove 1) (j.succAboveOrderEmb.monotone (by decide)) ≫
        tetraFaceMap B i (j.succAbove 0) (j.succAbove 1)) ≫
        eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hx hy) =
      SSet.yonedaEquiv.symm (Edge.id (coherentNerveMorphismPoint p hs ht)).edge := by
  let F := SSet.yonedaEquiv (boundary.ι i ≫ B)
  let G := cosimplicialThickening.{u}.map (SimplexCategory.δ j)
  have hp' : G ≫ F = p :=
    (SSet.yonedaEquiv_naturality (SimplexCategory.δ j) (boundary.ι i ≫ B)).trans hp
  have hm := RealizedCoherentBoundary.map_eq_of_eq hp' (node 0) (node 1)
  rw [← yonedaEquiv_const_path, Equiv.symm_apply_apply]
  have ha : edgePath.{u} (j.succAbove 0) (j.succAbove 1)
        (j.succAboveOrderEmb.monotone (by decide)) =
      SSet.const (nerveEquiv.symm (endpoint (j.succAbove 0) (j.succAbove 1)
        (j.succAboveOrderEmb.monotone (by decide)))) := by
    apply SSet.yonedaEquiv.injective
    rw [edgePath, Equiv.apply_symm_apply, yonedaEquiv_const_path]
    exact congrArg Edge.edge (nerve.edgeMk_id _)
  rw [ha, Category.assoc, SSet.const_comp]
  apply congrArg SSet.const
  unfold tetraFaceMap coherentNerveMorphismPoint
  rw [Category.assoc, eqToHom_trans]
  have hc : (G.map (node 0) (node 1)).app (op ⦋0⦌)
      (nerveEquiv.symm (endpoint (0 : Fin 2) 1 (by decide))) =
    nerveEquiv.symm (endpoint (j.succAbove 0) (j.succAbove 1)
      (j.succAboveOrderEmb.monotone (by decide))) := by
    erw [nerveMap_app_mk₀]
    exact congrArg ComposableArrows.mk₀ (endpoint_map (SimplexCategory.δ j).toOrderHom 0 1 (by decide))
  have hh : G.map (node 0) (node 1) ≫ F.map (G.obj (node 0)) (G.obj (node 1)) ≫
      eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w)
        ((tetraFaceObjEq B i (j.succAbove 0)).trans hx)
        ((tetraFaceObjEq B i (j.succAbove 1)).trans hy)) =
      p.map (node 0) (node 1) ≫ eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hs ht) := by
    rw [← Category.assoc]
    change (G ≫ F).map (node 0) (node 1) ≫ _ = _
    let k := congrArg (fun T : cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ D ↦
      T.obj (node 0) ⟶[SSet.{u}] T.obj (node 1)) hp'
    let l := congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hs ht
    rw [show congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w)
        ((tetraFaceObjEq B i (j.succAbove 0)).trans hx)
        ((tetraFaceObjEq B i (j.succAbove 1)).trans hy) = k.trans l from Subsingleton.elim ..,
      ← eqToHom_trans k l, ← Category.assoc, hm]
  have hev := congrArg (fun f ↦ f.app (op ⦋0⦌)
    (nerveEquiv.symm (endpoint (0 : Fin 2) 1 (by decide)))) hh
  rwa [NatTrans.comp_app, ConcreteCategory.comp_apply, hc] at hev

set_option backward.isDefEq.respectTransparency false in
/-- Compatible faces specify a map on the boundary. -/
private theorem exists_boundary_of_faces {C : SSet.{u}} {n : ℕ}
    (t : Fin (n + 3) → ((Δ[n + 1] : SSet.{u}) ⟶ C))
    (ht : ∀ i j : Fin (n + 2), i ≤ j →
      stdSimplex.δ i ≫ t j.succ = stdSimplex.δ j ≫ t i.castSucc) :
    ∃ b : (∂Δ[n + 2] : SSet.{u}) ⟶ C, ∀ i, boundary.ι i ≫ b = t i := by
  have agree {q : SimplexCategory} (i j : Fin (n + 3)) (a b : q ⟶ ⦋n + 1⦌)
      (hab : a ≫ SimplexCategory.δ i = b ≫ SimplexCategory.δ j) :
      (t i).app (op q) (stdSimplex.objEquiv.symm a) =
        (t j).app (op q) (stdSimplex.objEquiv.symm b) := by
    have ordered (i j : Fin (n + 3)) (a b : q ⟶ ⦋n + 1⦌) (hij : i < j)
        (hab : a ≫ SimplexCategory.δ i = b ≫ SimplexCategory.δ j) :
        (t i).app (op q) (stdSimplex.objEquiv.symm a) =
          (t j).app (op q) (stdSimplex.objEquiv.symm b) := by
      obtain ⟨p, rfl⟩ : ∃ p : Fin (n + 2), p.castSucc = i :=
        ⟨i.castLT (by omega), Fin.castSucc_castLT i _⟩
      obtain ⟨r, rfl⟩ : ∃ r : Fin (n + 2), r.succ = j :=
        ⟨j.pred hij.ne_zero, Fin.succ_pred j _⟩
      have hpr : p ≤ r := Fin.castSucc_lt_succ_iff.mp hij
      have hmiss (k : Fin (q.len + 1)) : b.toOrderHom k ≠ p := by
        intro hk
        have hh := congrArg (fun f : q ⟶ ⦋n + 2⦌ ↦ f.toOrderHom k) hab
        change p.castSucc.succAbove (a.toOrderHom k) = r.succ.succAbove (b.toOrderHom k) at hh
        rw [hk, Fin.succAbove_of_castSucc_lt _ _ hij] at hh
        exact Fin.succAbove_ne _ _ hh
      obtain ⟨c, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' b p hmiss
      have ha : a = c ≫ SimplexCategory.δ r := by
        apply (cancel_mono (SimplexCategory.δ p.castSucc)).1
        rw [hab, Category.assoc, SimplexCategory.δ_comp_δ hpr, ← Category.assoc]
      rw [ha, stdSimplex.objEquiv_symm_comp, stdSimplex.objEquiv_symm_comp]
      exact congrArg (fun f : (Δ[n] : SSet.{u}) ⟶ C ↦
        f.app (op q) (stdSimplex.objEquiv.symm c)) (ht p r hpr).symm
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact ordered i j a b hij hab
    · rw [(cancel_mono (SimplexCategory.δ i)).1 hab]
    · exact (ordered j i b a hij hab.symm).symm
  have factor (q : SimplexCategoryᵒᵖ) (s : (∂Δ[n + 2] : SSet.{u}).obj q) :
      ∃ (i : Fin (n + 3)) (a : q.unop ⟶ ⦋n + 1⦌),
        stdSimplex.objEquiv s.val = a ≫ SimplexCategory.δ i :=
    SimplexCategory.eq_comp_δ_of_not_surjective _ s.property
  choose i a ha using factor
  let eval (q : SimplexCategoryᵒᵖ) (s : (∂Δ[n + 2] : SSet.{u}).obj q) :=
    (t (i q s)).app q (stdSimplex.objEquiv.symm (a q s))
  have eval_face (q : SimplexCategoryᵒᵖ) (s : (∂Δ[n + 2] : SSet.{u}).obj q)
      (j : Fin (n + 3)) (b : q.unop ⟶ ⦋n + 1⦌)
      (hb : stdSimplex.objEquiv s.val = b ≫ SimplexCategory.δ j) :
      eval q s = (t j).app q (stdSimplex.objEquiv.symm b) :=
    agree _ _ _ _ ((ha q s).symm.trans hb)
  let b : (∂Δ[n + 2] : SSet.{u}) ⟶ C :=
    { app := fun q ↦ ↾(eval q)
      naturality := fun q r f ↦ by
        ext s
        change eval r ((∂Δ[n + 2] : SSet.{u}).map f s) = C.map f (eval q s)
        rw [eval_face r _ (i q s) (f.unop ≫ a q s) (by
          change f.unop ≫ stdSimplex.objEquiv s.val = _
          rw [ha q s, Category.assoc])]
        exact ((t (i q s)).naturality_apply f (stdSimplex.objEquiv.symm (a q s))) }
  refine ⟨b, fun j ↦ ?_⟩
  ext q s
  change eval q ((boundary.ι j).app q s) = _
  exact eval_face q _ j (stdSimplex.objEquiv s) (by
    change stdSimplex.objEquiv ((stdSimplex.δ j).app q s) = _
    obtain ⟨k, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
    rw [Equiv.apply_symm_apply]
    exact stdSimplex.objEquiv.{u}.apply_symm_apply (k ≫ SimplexCategory.δ j))


set_option backward.isDefEq.respectTransparency false in
private theorem tetraFaceVertex_of_edge {C : SSet.{u}} (B : (∂Δ[3] : SSet.{u}) ⟶ C)
    (i : Fin 4) (j : Fin 3) {x y : C _⦋0⦌} (e : Edge x y)
    (he : stdSimplex.δ j ≫ boundary.ι i ≫ B = SSet.yonedaEquiv.symm e.edge) (k : Fin 2) :
    B.app (op ⦋0⦌) (boundaryPoint 2 (i.succAbove (j.succAbove k))) = if k = 0 then x else y := by
  rw [← boundaryFaceVertex i (j.succAbove k)]
  have hv : (stdSimplex.δ j).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) =
      stdSimplex.obj₀Equiv.symm (j.succAbove k) := by
    apply stdSimplex.ext
    intro l
    obtain rfl : l = 0 := Fin.eq_zero l
    rfl
  rw [← hv]
  exact (congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ C ↦
    f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k)) he).trans (edge_map_vertex e k)

set_option backward.isDefEq.respectTransparency false in
private theorem realizationTetraFaceEdge_const_at {C : SSet.{u}} (B : (∂Δ[3] : SSet.{u}) ⟶ C) :
    let D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)
    let η := topologicalCoherentRealizationAdjunction.unit.app C
    let B' : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D := B ≫ η
    ∀ (i : Fin 4) (j : Fin 3) {x y : C _⦋0⦌} (e : Edge x y)
      (hx : tetraVertex B' (i.succAbove (j.succAbove 0)) = coherentRealizationMappingObject x)
      (hy : tetraVertex B' (i.succAbove (j.succAbove 1)) = coherentRealizationMappingObject y),
      stdSimplex.δ j ≫ boundary.ι i ≫ B = SSet.yonedaEquiv.symm e.edge →
      (edgePath (j.succAbove 0) (j.succAbove 1) (j.succAboveOrderEmb.monotone (by decide)) ≫
          tetraFaceMap B' i (j.succAbove 0) (j.succAbove 1)) ≫
          eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hx hy) =
        SSet.yonedaEquiv.symm (Edge.id (coherentRealizationMorphismPoint e)).edge := by
  intro D η B' i j x y e hx hy he
  have he' : stdSimplex.δ j ≫ boundary.ι i ≫ B' = SSet.yonedaEquiv.symm e.edge ≫ η := by
    change stdSimplex.δ j ≫ boundary.ι i ≫ B ≫ η = _
    rw [← reassoc_of% he]
  have hh : SSet.yonedaEquiv (stdSimplex.δ j ≫ boundary.ι i ≫ B') =
      η.app (op ⦋1⦌) e.edge := by
    rw [he', SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  exact tetraFaceEdge_const_at B' i j hx hy _ hh
    (realization_morphism_obj e 0) (realization_morphism_obj e 1)

set_option backward.isDefEq.respectTransparency false in
private theorem transport_lift_eComp {D : SmallSimplicialCategory.{u}} {K : SSet.{u}}
    {x y z x' y' z' : D} (hx : x = x') (hy : y = y') (hz : z = z')
    (f : K ⟶ (x ⟶[SSet.{u}] y)) (g : K ⟶ (y ⟶[SSet.{u}] z)) :
    (lift f g ≫ eComp SSet.{u} x y z) ≫
        eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hx hz) =
      lift (f ≫ eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hx hy))
        (g ≫ eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hy hz)) ≫
        eComp SSet.{u} x' y' z' := by
  subst x' y' z'
  simp only [eqToHom_refl, Category.comp_id]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transport the precomposition whiskering side of a tetrahedron to the enriched composition
of a prescribed face edge and the coherent edge of a triangular face. -/
theorem tetraSidePrecomposePath_to_edge_at {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D)
    {b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D}
    (t : NerveFillers b) (ht : boundary.ι 0 ≫ B = t.val)
    {x y z : D} (hx : tetraVertex B 0 = x) (hy : tetraVertex B 1 = y)
    (hz : tetraVertex B 3 = z) (hm : endpointHom b = (y ⟶[SSet.{u}] z))
    {a c : (y ⟶[SSet.{u}] z) _⦋0⦌}
    (ha : (eqToHom hm).app (op ⦋0⦌) (coherentNerveTriangleEndpoint b 1) = a)
    (hc : (eqToHom hm).app (op ⦋0⦌) (coherentNerveTriangleEndpoint b 0) = c)
    (e : (simplicialNerveFunctor.obj D) _⦋1⦌)
    (he : stdSimplex.δ (2 : Fin 3) ≫ boundary.ι 3 ≫ B = SSet.yonedaEquiv.symm e)
    (h₀ : e.obj ⟨ULift.up 0⟩ = x) (h₁ : e.obj ⟨ULift.up 1⟩ = y) :
    tetraSidePrecomposePath B ≫
        eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hx hz) =
      SSet.yonedaEquiv.symm (enrichedCompositionEdge
        (Edge.id (coherentNerveEdgePoint e h₀ h₁))
        (edgeMapAt (coherentNerveTriangleEdge b t) (eqToHom hm) ha hc)).edge := by
  have hp : SSet.yonedaEquiv (stdSimplex.δ 2 ≫ boundary.ι 3 ≫ B) = e := by
    rw [he]
    exact SSet.yonedaEquiv.apply_symm_apply e
  have he' : (tetraFaceEdgePath B 3 0 1 (by decide)) ≫
        eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hx hy) =
      SSet.yonedaEquiv.symm (Edge.id (coherentNerveEdgePoint e h₀ h₁)).edge := by
    rw [coherentNerveEdgePoint_eq]
    exact tetraFaceEdge_const_at B 3 2 hx hy e hp h₀ h₁
  change (lift (tetraFaceEdgePath B 3 0 1 (by decide)) (tetraTrianglePath B 0) ≫
      eComp SSet.{u} (tetraVertex B 0) (tetraVertex B 1) (tetraVertex B 3)) ≫
      eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hx hz) = _
  rw [transport_lift_eComp hx hy hz, he']
  have hpath := tetraTrianglePath_to_edge_at B 0 t ht hy hz hm ha hc
  rw [hpath]
  exact lift_enrichedCompositionEdge (Edge.id (coherentNerveEdgePoint e h₀ h₁)) _

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transport the postcomposition whiskering side of a tetrahedron to the enriched composition
of the coherent edge of a triangular face and a prescribed face edge. -/
theorem tetraSidePostcomposePath_to_edge_at {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D)
    {b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D}
    (t : NerveFillers b) (ht : boundary.ι 3 ≫ B = t.val)
    {x y z : D} (hx : tetraVertex B 0 = x) (hy : tetraVertex B 2 = y)
    (hz : tetraVertex B 3 = z) (hm : endpointHom b = (x ⟶[SSet.{u}] y))
    {a c : (x ⟶[SSet.{u}] y) _⦋0⦌}
    (ha : (eqToHom hm).app (op ⦋0⦌) (coherentNerveTriangleEndpoint b 1) = a)
    (hc : (eqToHom hm).app (op ⦋0⦌) (coherentNerveTriangleEndpoint b 0) = c)
    (e : (simplicialNerveFunctor.obj D) _⦋1⦌)
    (he : stdSimplex.δ (0 : Fin 3) ≫ boundary.ι 0 ≫ B = SSet.yonedaEquiv.symm e)
    (h₀ : e.obj ⟨ULift.up 0⟩ = y) (h₁ : e.obj ⟨ULift.up 1⟩ = z) :
    tetraSidePostcomposePath B ≫
        eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hx hz) =
      SSet.yonedaEquiv.symm (enrichedCompositionEdge
        (edgeMapAt (coherentNerveTriangleEdge b t) (eqToHom hm) ha hc)
        (Edge.id (coherentNerveEdgePoint e h₀ h₁))).edge := by
  have hp : SSet.yonedaEquiv (stdSimplex.δ 0 ≫ boundary.ι 0 ≫ B) = e := by
    rw [he]
    exact SSet.yonedaEquiv.apply_symm_apply e
  have he' : (tetraFaceEdgePath B 0 1 2 (by decide)) ≫
        eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hy hz) =
      SSet.yonedaEquiv.symm (Edge.id (coherentNerveEdgePoint e h₀ h₁)).edge := by
    rw [coherentNerveEdgePoint_eq]
    exact tetraFaceEdge_const_at B 0 0 hy hz e hp h₀ h₁
  change (lift (tetraTrianglePath B 3) (tetraFaceEdgePath B 0 1 2 (by decide)) ≫
      eComp SSet.{u} (tetraVertex B 0) (tetraVertex B 2) (tetraVertex B 3)) ≫
      eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) hx hz) = _
  rw [transport_lift_eComp hx hy hz, he']
  have hpath := tetraTrianglePath_to_edge_at B 3 t ht hx hy hm ha hc
  rw [hpath]
  exact lift_enrichedCompositionEdge _ (Edge.id (coherentNerveEdgePoint e h₀ h₁))

set_option backward.isDefEq.respectTransparency false in
private theorem exists_tetrahedron_iff_prescribed_triangle_classes
    {C : SSet.{u}} [C.Quasicategory] {x₀ x₁ x₂ x₃ : C _⦋0⦌}
    {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂} {e₂₃ : Edge x₂ x₃}
    {e₀₂ : Edge x₀ x₂} {e₁₃ : Edge x₁ x₃} {e₀₃ : Edge x₀ x₃}
    (b₀ : PrescribedTriangleBoundary e₁₂ e₂₃ e₁₃)
    (b₁ : PrescribedTriangleBoundary e₀₂ e₂₃ e₀₃)
    (b₂ : PrescribedTriangleBoundary e₀₁ e₁₃ e₀₃)
    (b₃ : PrescribedTriangleBoundary e₀₁ e₁₂ e₀₂)
    (t₀ : b₀.Fillers) (t₁ : b₁.Fillers) (t₂ : b₂.Fillers) (t₃ : b₃.Fillers) :
    (∃ t : (Δ[3] : SSet.{u}) ⟶ C,
      ∀ i : Fin 4, stdSimplex.δ i ≫ t = ![t₀.val, t₁.val, t₂.val, t₃.val] i) ↔
      SSet.FundamentalGroupoid.homMk (b₂.edge t₂) ≫
          SSet.FundamentalGroupoid.homMk
            (enrichedCompositionEdge (Edge.id (coherentRealizationMorphismPoint e₀₁)) (b₀.edge t₀)) =
        SSet.FundamentalGroupoid.homMk (b₁.edge t₁) ≫
          SSet.FundamentalGroupoid.homMk
            (enrichedCompositionEdge (b₃.edge t₃) (Edge.id (coherentRealizationMorphismPoint e₂₃))) ≫
          eqToHom (congrArg SSet.FundamentalGroupoid.mk (enrichedCompositionVertex_assoc
            (coherentRealizationMorphismPoint e₀₁) (coherentRealizationMorphismPoint e₁₂)
            (coherentRealizationMorphismPoint e₂₃))) := by
  let t : Fin 4 → ((Δ[2] : SSet.{u}) ⟶ C) := ![t₀.val, t₁.val, t₂.val, t₃.val]
  have f₀ (i : Fin 3) : stdSimplex.δ i ≫ t 0 = boundary.ι i ≫ b₀.map := b₀.face t₀ i
  have f₁ (i : Fin 3) : stdSimplex.δ i ≫ t 1 = boundary.ι i ≫ b₁.map := b₁.face t₁ i
  have f₂ (i : Fin 3) : stdSimplex.δ i ≫ t 2 = boundary.ι i ≫ b₂.map := b₂.face t₂ i
  have f₃ (i : Fin 3) : stdSimplex.δ i ≫ t 3 = boundary.ι i ≫ b₃.map := b₃.face t₃ i
  obtain ⟨B, hB⟩ := exists_boundary_of_faces t (fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact ((f₁ 0).trans b₁.last).trans ((f₀ 0).trans b₀.last).symm
    · exact ((f₂ 0).trans b₂.last).trans ((f₀ 1).trans b₀.long).symm
    · exact ((f₃ 0).trans b₃.last).trans ((f₀ 2).trans b₀.first).symm
    · exact False.elim ((by decide : ¬ (1 : Fin 3) ≤ 0) hij)
    · exact ((f₂ 1).trans b₂.long).trans ((f₁ 1).trans b₁.long).symm
    · exact ((f₃ 1).trans b₃.long).trans ((f₁ 2).trans b₁.first).symm
    · exact False.elim ((by decide : ¬ (2 : Fin 3) ≤ 0) hij)
    · exact False.elim ((by decide : ¬ (2 : Fin 3) ≤ 1) hij)
    · exact ((f₃ 2).trans b₃.first).trans ((f₂ 2).trans b₂.first).symm)
  let D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)
  let η := topologicalCoherentRealizationAdjunction.unit.app C
  let B' : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D := B ≫ η
  let V : Fin 4 → D := fun i ↦ coherentRealizationMappingObject (![x₀, x₁, x₂, x₃] i)
  have e01 : stdSimplex.δ (2 : Fin 3) ≫ boundary.ι 3 ≫ B = SSet.yonedaEquiv.symm e₀₁.edge := by
    rw [hB, f₃, b₃.first]
  have e23 : stdSimplex.δ (0 : Fin 3) ≫ boundary.ι 0 ≫ B = SSet.yonedaEquiv.symm e₂₃.edge := by
    rw [hB, f₀, b₀.last]
  have hV (i : Fin 4) : tetraVertex B' i = V i := by
    fin_cases i
    · exact realization_boundary_obj B 0 (tetraFaceVertex_of_edge B 3 2 e₀₁ e01 0)
    · exact realization_boundary_obj B 1 (tetraFaceVertex_of_edge B 3 2 e₀₁ e01 1)
    · exact realization_boundary_obj B 2 (tetraFaceVertex_of_edge B 0 0 e₂₃ e23 0)
    · exact realization_boundary_obj B 3 (tetraFaceVertex_of_edge B 0 0 e₂₃ e23 1)
  have tface (i : Fin 4) : boundary.ι i ≫ B' = t i ≫ η := by
    rw [show B' = B ≫ η from rfl, ← Category.assoc, hB]
  have s₀ := tetraTrianglePath_to_edge_at B' 0 (b₀.realizationFiller t₀) (tface 0)
    (hV 1) (hV 3) b₀.hom_eq b₀.endpoints.1 b₀.endpoints.2
  have s₁ := tetraTrianglePath_to_edge_at B' 1 (b₁.realizationFiller t₁) (tface 1)
    (hV 0) (hV 3) b₁.hom_eq b₁.endpoints.1 b₁.endpoints.2
  have s₂ := tetraTrianglePath_to_edge_at B' 2 (b₂.realizationFiller t₂) (tface 2)
    (hV 0) (hV 3) b₂.hom_eq b₂.endpoints.1 b₂.endpoints.2
  have s₃ := tetraTrianglePath_to_edge_at B' 3 (b₃.realizationFiller t₃) (tface 3)
    (hV 0) (hV 2) b₃.hom_eq b₃.endpoints.1 b₃.endpoints.2
  have p01 : (edgePath 0 1 (by decide) ≫ tetraFaceMap B' 3 0 1) ≫
        eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) (hV 0) (hV 1)) =
      SSet.yonedaEquiv.symm (Edge.id (coherentRealizationMorphismPoint e₀₁)).edge :=
    realizationTetraFaceEdge_const_at B 3 2 e₀₁ (hV 0) (hV 1) e01
  have p23 : (edgePath 1 2 (by decide) ≫ tetraFaceMap B' 0 1 2) ≫
        eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) (hV 2) (hV 3)) =
      SSet.yonedaEquiv.symm (Edge.id (coherentRealizationMorphismPoint e₂₃)).edge :=
    realizationTetraFaceEdge_const_at B 0 0 e₂₃ (hV 2) (hV 3) e23
  have w₀ : coherentNerveTetrahedronSide B' 0 1 ≫
        eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) (hV 0) (hV 3)) =
      SSet.yonedaEquiv.symm (enrichedCompositionEdge
        (Edge.id (coherentRealizationMorphismPoint e₀₁)) (b₀.edge t₀)).edge := by
    change (lift (edgePath 0 1 (by decide) ≫ tetraFaceMap B' 3 0 1)
        (tetraTrianglePath B' 0) ≫ eComp SSet.{u} (tetraVertex B' 0)
          (tetraVertex B' 1) (tetraVertex B' 3)) ≫ _ = _
    rw [transport_lift_eComp (hV 0) (hV 1) (hV 3), p01, s₀]
    exact lift_enrichedCompositionEdge (D := D) (Edge.id (coherentRealizationMorphismPoint e₀₁)) (b₀.edge t₀)
  have w₃ : coherentNerveTetrahedronSide B' 1 1 ≫
        eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) (hV 0) (hV 3)) =
      SSet.yonedaEquiv.symm (enrichedCompositionEdge
        (b₃.edge t₃) (Edge.id (coherentRealizationMorphismPoint e₂₃))).edge := by
    change (lift (tetraTrianglePath B' 3)
        (edgePath 1 2 (by decide) ≫ tetraFaceMap B' 0 1 2) ≫
          eComp SSet.{u} (tetraVertex B' 0) (tetraVertex B' 2) (tetraVertex B' 3)) ≫ _ = _
    rw [transport_lift_eComp (hV 0) (hV 2) (hV 3), s₃, p23]
    exact lift_enrichedCompositionEdge (D := D) (b₃.edge t₃) (Edge.id (coherentRealizationMorphismPoint e₂₃))
  have criterion := tetrahedron_whiskering_at_vertices B V hV
    (coherentRealizationMorphismPoint e₀₁) (coherentRealizationMorphismPoint e₁₂)
    (coherentRealizationMorphismPoint e₂₃) (coherentRealizationMorphismPoint e₀₂)
    (coherentRealizationMorphismPoint e₁₃) (coherentRealizationMorphismPoint e₀₃)
    (b₀.edge t₀) (b₁.edge t₁) (b₂.edge t₂) (b₃.edge t₃) s₂ w₀ s₁ w₃
  constructor
  · rintro ⟨T, hT⟩
    apply criterion.mp
    refine ⟨T, boundary.hom_ext fun i ↦ ?_⟩
    rw [boundary.ι_ι_assoc, hB, hT]
  · intro h
    obtain ⟨T, hT⟩ := criterion.mpr h
    exact ⟨T, fun i ↦ (boundary.ι_ι_assoc i T).symm.trans
      ((congrArg (boundary.ι i ≫ ·) hT).trans (hB i))⟩

private theorem edgeMap_face {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) (i : Fin 2) :
    stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge =
      SSet.const (if i = 0 then y else x) := by
  rw [edgeMap_δ, SSet.yonedaEquiv_symm_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_prescribedTriangleBoundary {C : SSet.{u}} {x y z : C _⦋0⦌}
    (e₀₁ : Edge x y) (e₁₂ : Edge y z) (e₀₂ : Edge x z) :
    Nonempty (PrescribedTriangleBoundary e₀₁ e₁₂ e₀₂) := by
  let f : Fin 3 → ((Δ[1] : SSet.{u}) ⟶ C) :=
    ![SSet.yonedaEquiv.symm e₁₂.edge, SSet.yonedaEquiv.symm e₀₂.edge,
      SSet.yonedaEquiv.symm e₀₁.edge]
  obtain ⟨b, hb⟩ := exists_boundary_of_faces f (fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e₀₂.edge =
        stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e₁₂.edge
      rw [edgeMap_face, edgeMap_face]
      rfl
    · change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e₀₁.edge =
        stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e₁₂.edge
      rw [edgeMap_face, edgeMap_face]
      rfl
    · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) hij)
    · change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e₀₁.edge =
        stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e₀₂.edge
      rw [edgeMap_face, edgeMap_face]
      rfl)
  exact ⟨⟨b, hb 2, hb 0, hb 1⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The four faces of each cell of the comparison in HTT Proposition 4.4.5.20
are realized in the original quasicategory. Each shared face is the same
literal triangle in both neighboring cells. -/
theorem exists_idempotent_comparison_tetrahedra {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (e : Edge x x) (he : HasCoherentIdempotentTriangle (coherentRealizationEndomorphismPoint e))
    (φ : ℕ → Edge x y) (σ : ℕ → ((Δ[2] : SSet.{u}) ⟶ C))
    (h₂ : ∀ n, stdSimplex.δ (2 : Fin 3) ≫ σ n = SSet.yonedaEquiv.symm e.edge)
    (h₀ : ∀ n, stdSimplex.δ (0 : Fin 3) ≫ σ n = SSet.yonedaEquiv.symm (φ (n + 1)).edge)
    (h₁ : ∀ n, stdSimplex.δ (1 : Fin 3) ≫ σ n = SSet.yonedaEquiv.symm (φ n).edge) :
    ∃ (σ' : (Δ[2] : SSet.{u}) ⟶ C) (τ : ℕ → ((Δ[2] : SSet.{u}) ⟶ C))
      (T : ℕ → ((Δ[3] : SSet.{u}) ⟶ C)),
      (∀ i : Fin 3, stdSimplex.δ i ≫ σ' = SSet.yonedaEquiv.symm e.edge) ∧
      (∀ n, stdSimplex.δ (0 : Fin 3) ≫ τ n = SSet.yonedaEquiv.symm (φ 0).edge) ∧
      ∀ n (i : Fin 4), stdSimplex.δ i ≫ T n = ![τ (n + 1), τ n, σ n, σ'] i := by
  let a := coherentRealizationMorphismPoint e
  let p (n : ℕ) := coherentRealizationMorphismPoint (φ n)
  have h : HasCoherentIdempotentTriangle a := by
    simpa only [a, coherentRealizationMorphismPoint_loop] using he
  obtain ⟨j, hj⟩ := h
  obtain ⟨b⟩ := exists_prescribedTriangleBoundary e e e
  obtain ⟨s, hs⟩ := b.exists_filler j.hom
  have hcoh : SSet.FundamentalGroupoid.homMk (enrichedEndomorphismEdgeComp (b.edge s) (Edge.id a)) ≫
      eqToHom (congrArg SSet.FundamentalGroupoid.mk (enrichedEndomorphismComp_assoc a a a)) =
    SSet.FundamentalGroupoid.homMk (enrichedEndomorphismEdgeComp (Edge.id a) (b.edge s)) := by
    change (enrichedGroupoidComp _ _ _).map (Prod.mkHom j.hom (𝟙 (SSet.FundamentalGroupoid.mk a))) ≫ _ =
        (enrichedGroupoidComp _ _ _).map (Prod.mkHom (𝟙 (SSet.FundamentalGroupoid.mk a)) j.hom) at hj
    rw [← hs, ← SSet.FundamentalGroupoid.homMk_id a,
      enrichedGroupoidComp_map_homMk, enrichedGroupoidComp_map_homMk] at hj
    exact hj
  let bσ (n : ℕ) : PrescribedTriangleBoundary e (φ (n + 1)) (φ n) :=
    PrescribedTriangleBoundary.ofTriangle (σ n) (h₂ n) (h₀ n) (h₁ n)
  let tσ (n : ℕ) : (bσ n).Fillers := ⟨σ n, rfl⟩
  let α (n : ℕ) := (bσ n).edge (tσ n)
  let _ : (coherentRealizationMappingObject x ⟶[SSet.{u}] coherentRealizationMappingObject y).KanComplex :=
    singularEnrichmentHom_kanComplex _ _ _
  obtain ⟨ρ, hρ⟩ := exists_enriched_whiskering_comparison_sequence (b.edge s) hcoh p α
  let bτ (n : ℕ) : PrescribedTriangleBoundary e (φ 0) (φ n) :=
    Classical.choice (exists_prescribedTriangleBoundary e (φ 0) (φ n))
  choose tτ htτ using fun n ↦ (bτ n).exists_filler (SSet.FundamentalGroupoid.homMk (ρ n))
  have hT (n : ℕ) := (exists_tetrahedron_iff_prescribed_triangle_classes
    (bτ (n + 1)) (bτ n) (bσ n) b (tτ (n + 1)) (tτ n) (tσ n) s).2 (by
      rw [← enrichedGroupoidComp_map_homMk, ← enrichedGroupoidComp_map_homMk,
        htτ n, htτ (n + 1), enrichedGroupoidComp_map_homMk, enrichedGroupoidComp_map_homMk]
      exact hρ n)
  choose T hT using hT
  refine ⟨s.val, fun n ↦ (tτ n).val, T, fun i ↦ ?_, fun n ↦ ((bτ n).face _ 0).trans (bτ n).last,
    hT⟩
  rw [b.face]
  fin_cases i
  · exact b.last
  · exact b.long
  · exact b.first

set_option backward.isDefEq.respectTransparency false in
/-- The coherence condition is equivalent to a literal tetrahedron with a
single prescribed triangle on its four faces and the original edge on
each edge of that triangle. -/
theorem hasCoherentIdempotentTriangle_iff_exists_tetrahedron
    {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌} (e : Edge x x) :
    HasCoherentIdempotentTriangle (coherentRealizationEndomorphismPoint e) ↔
      ∃ (s : (Δ[2] : SSet.{u}) ⟶ C) (t : (Δ[3] : SSet.{u}) ⟶ C),
        (∀ i : Fin 3, stdSimplex.δ i ≫ s = SSet.yonedaEquiv.symm e.edge) ∧
        ∀ i : Fin 4, stdSimplex.δ i ≫ t = s := by
  rw [← coherentRealizationMorphismPoint_loop e]
  let a := coherentRealizationMorphismPoint e
  constructor
  · intro h
    obtain ⟨j, hj⟩ := h
    obtain ⟨b⟩ := exists_prescribedTriangleBoundary e e e
    obtain ⟨s, hs⟩ := b.exists_filler j.hom
    have hc := hj
    change (enrichedGroupoidComp _ _ _).map (Prod.mkHom j.hom (𝟙 (SSet.FundamentalGroupoid.mk a))) ≫ _ =
        (enrichedGroupoidComp _ _ _).map (Prod.mkHom (𝟙 (SSet.FundamentalGroupoid.mk a)) j.hom) at hc
    rw [← hs, ← SSet.FundamentalGroupoid.homMk_id a, enrichedGroupoidComp_map_homMk,
      enrichedGroupoidComp_map_homMk] at hc
    obtain ⟨t, ht⟩ := (exists_tetrahedron_iff_prescribed_triangle_classes b b b b s s s s).2
      (congrArg (SSet.FundamentalGroupoid.homMk (b.edge s) ≫ ·) hc.symm)
    refine ⟨s.val, t, fun i ↦ ?_, fun i ↦ (ht i).trans ?_⟩
    · rw [b.face]
      fin_cases i
      · exact b.last
      · exact b.long
      · exact b.first
    · fin_cases i <;> rfl
  · rintro ⟨s, t, hs, ht⟩
    let b := PrescribedTriangleBoundary.ofTriangle s (hs 2) (hs 0) (hs 1)
    let s' : b.Fillers := ⟨s, rfl⟩
    let h := SSet.FundamentalGroupoid.homMk (b.edge s')
    have hh := (exists_tetrahedron_iff_prescribed_triangle_classes b b b b s' s' s' s').1
      ⟨t, fun i ↦ (ht i).trans (by fin_cases i <;> rfl)⟩
    have hc := (cancel_epi h).1 hh.symm
    refine ⟨asIso h, ?_⟩
    change (enrichedGroupoidComp _ _ _).map (Prod.mkHom h (𝟙 (SSet.FundamentalGroupoid.mk a))) ≫ _ =
      (enrichedGroupoidComp _ _ _).map (Prod.mkHom (𝟙 (SSet.FundamentalGroupoid.mk a)) h)
    rw [← SSet.FundamentalGroupoid.homMk_id a, enrichedGroupoidComp_map_homMk,
      enrichedGroupoidComp_map_homMk]
    exact hc

/-- A simplicial map of quasicategories preserves the coherence condition on
the original endomorphism. -/
theorem HasCoherentIdempotentTriangle.map {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {x : C _⦋0⦌} {e : Edge x x}
    (h : HasCoherentIdempotentTriangle (coherentRealizationEndomorphismPoint e)) (f : C ⟶ D) :
    HasCoherentIdempotentTriangle (coherentRealizationEndomorphismPoint (e.map f)) := by
  obtain ⟨s, t, hs, ht⟩ := (hasCoherentIdempotentTriangle_iff_exists_tetrahedron e).1 h
  refine (hasCoherentIdempotentTriangle_iff_exists_tetrahedron (e.map f)).2
    ⟨s ≫ f, t ≫ f, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [← Category.assoc, hs, SSet.yonedaEquiv_symm_comp]
    rfl
  · rw [← Category.assoc, ht]

end PrescribedComparison

set_option backward.isDefEq.respectTransparency false in
/-- The retraction step of HTT Proposition 4.4.5.20 (printed p. 311).
Once the comparison cone gives an edge back to the colimit cone, initiality
gives a literal triangle from the colimit cone through the other cone and
back. Projection sends this triangle to the retract of the two cone points
and retains the prescribed comparison edge. -/
theorem exists_retraction_triangle_of_colimit_comparison {K C : SSet.{u}} [C.Quasicategory]
    {p : K ⟶ C} {c d : (simplicialUndercategory p) _⦋0⦌} (hc : IsInfinityColimit p c)
    (r : Edge d c) :
    ∃ i : Edge c d, Nonempty (Edge.CompStruct i r (Edge.id c)) := by
  let U := simplicialUndercategory p
  let _ : U.Quasicategory := quasicategory_simplicialUndercategory p
  obtain ⟨h⟩ := hc.isHInitial.isInitial_homotopyCategory
  let E := toEdgeHomotopyCategory U
  let f := h.to (SSet.HomotopyCategory.mk d)
  obtain ⟨i, hi⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective (E.map f)
  refine ⟨Edge.ofTruncated i, ⟨Edge.CompStruct.ofTruncated
    (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac ?_)⟩⟩
  have hfac := congrArg E.map
    (h.hom_ext (f ≫ SSet.HomotopyCategory.homMk r) (SSet.HomotopyCategory.homMk (Edge.id c)))
  change E.map (f ≫ SSet.HomotopyCategory.homMk r) =
    E.map (SSet.HomotopyCategory.homMk (Edge.id c)) at hfac
  rw [Functor.map_comp, ← hi] at hfac
  change SSet.Truncated.HomotopyCategory₂.homMk i ≫
    (homotopyCategoryIsoEdgeHomotopyCategory U).hom.toFunctor.map (SSet.HomotopyCategory.homMk r) =
    (homotopyCategoryIsoEdgeHomotopyCategory U).hom.toFunctor.map
      (SSet.HomotopyCategory.homMk (Edge.id c)) at hfac
  rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
    homotopyCategoryIsoEdgeHomotopyCategory_hom_map] at hfac
  exact hfac

section SequentialRetraction

private theorem joinStdIso_inv_naturality {p q p' q' : ℕ}
    (f : ⦋p⦌ ⟶ ⦋p'⦌) (g : ⦋q⦌ ⟶ ⦋q'⦌) :
    SSet.stdSimplex.{u}.map (AugmentedSimplexCategory.tensorHomOf f g) ≫
        (simplicialJoinStdIso p' q').inv =
      (simplicialJoinStdIso p q).inv ≫
        simplicialJoinBifunctor.map (Prod.mkHom (SSet.stdSimplex.map f) (SSet.stdSimplex.map g)) := by
  apply (cancel_mono (simplicialJoinStdIso p' q').hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    simplicialJoinStdIso_naturality, Iso.inv_hom_id_assoc]

private theorem joinStdIso_left_point (i : Fin 2) :
    stdSimplex.δ.{u} i.castSucc ≫ (simplicialJoinStdIso 1 0).inv =
      (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (Prod.mkHom (stdSimplex.δ i) (𝟙 (Δ[0] : SSet.{u}))) := by
  have h : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
        SimplexCategory.δ i.castSucc := by fin_cases i <;> decide
  have hn := joinStdIso_inv_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  rw [h, CategoryTheory.Functor.map_id] at hn
  exact hn

private theorem joinStdIso_left_edge (i : Fin 2) :
    stdSimplex.δ.{u} (i.castLE (by decide) : Fin 4) ≫ (simplicialJoinStdIso 1 1).inv =
      (simplicialJoinStdIso 0 1).inv ≫ simplicialJoinBifunctor.map (Prod.mkHom (stdSimplex.δ i) (𝟙 (Δ[1] : SSet.{u}))) := by
  have h : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋1⦌) =
        SimplexCategory.δ (i.castLE (by decide) : Fin 4) := by fin_cases i <;> decide
  have hn := joinStdIso_inv_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋1⦌)
  rw [h, CategoryTheory.Functor.map_id] at hn
  exact hn

private theorem joinStdIso_right_edge (i : Fin 2) :
    stdSimplex.δ.{u} (i.natAdd 2) ≫ (simplicialJoinStdIso 1 1).inv =
      (simplicialJoinStdIso 1 0).inv ≫ simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.δ i)) := by
  have h : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋1⦌) (SimplexCategory.δ i) =
        SimplexCategory.δ (i.natAdd 2) := by fin_cases i <;> decide
  have hn := joinStdIso_inv_naturality.{u} (𝟙 ⦋1⦌) (SimplexCategory.δ i)
  rw [h, CategoryTheory.Functor.map_id] at hn
  exact hn

private abbrev spineVertex (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ (natSpine.{u} : SSet.{u}) :=
  stdSimplex.δ 1 ≫ natSpineSucc n

private theorem spineVertex_succ (n : ℕ) :
    stdSimplex.δ 0 ≫ natSpineSucc.{u} n = spineVertex (n + 1) :=
  natSpineSucc_target_source n

private abbrev spineConeCell {C : SSet.{u}}
    (c : simplicialJoin (natSpine.{u} : SSet.{u}) Δ[0] ⟶ C) (n : ℕ) :
    (Δ[2] : SSet.{u}) ⟶ C :=
  (simplicialJoinStdIso 1 0).inv ≫
    simplicialJoinBifunctor.map (Prod.mkHom (natSpineSucc n) (𝟙 (Δ[0] : SSet.{u}))) ≫ c

private abbrev spineConeLeg {C : SSet.{u}}
    (c : simplicialJoin (natSpine.{u} : SSet.{u}) Δ[0] ⟶ C) (n : ℕ) :
    (Δ[1] : SSet.{u}) ⟶ C :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (Prod.mkHom (spineVertex n) (𝟙 (Δ[0] : SSet.{u}))) ≫ c

set_option backward.isDefEq.respectTransparency false in
private theorem spineCell_face {C : SSet.{u}} (c : simplicialJoin (natSpine.{u} : SSet.{u}) Δ[0] ⟶ C)
    (n : ℕ) (i : Fin 2) :
    stdSimplex.δ (i.castSucc) ≫ spineConeCell c n = spineConeLeg c (if i = 0 then n + 1 else n) := by
  have h := joinStdIso_left_point.{u} i
  rw [spineConeCell, ← Category.assoc, h, Category.assoc, ← Category.assoc
    (simplicialJoinBifunctor.map _), ← Functor.map_comp]
  change (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map
    (Prod.mkHom (stdSimplex.δ i ≫ natSpineSucc n) (𝟙 _ ≫ 𝟙 _)) ≫ c = _
  rw [Category.id_comp]
  fin_cases i
  · rw [show stdSimplex.δ ((fun i : Fin 2 ↦ i) ⟨0, by decide⟩) ≫ natSpineSucc n =
        spineVertex (n + 1) from spineVertex_succ n]
    rfl
  · rfl

private theorem joinStdIso_edge_source :
    stdSimplex.δ.{u} (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv = simplicialJoinInl _ _ := by
  apply (cancel_mono (simplicialJoinStdIso 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
  exact congrArg (stdSimplex.{u}.map) (show SimplexCategory.δ (1 : Fin 2) =
    AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ from by decide)

private theorem joinStdIso_edge_target :
    stdSimplex.δ.{u} (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv = simplicialJoinInr _ _ := by
  apply (cancel_mono (simplicialJoinStdIso 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
  exact congrArg (stdSimplex.{u}.map) (show SimplexCategory.δ (0 : Fin 2) =
    AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ from by decide)

private theorem spineConeLeg_source {C : SSet.{u}} (c : simplicialJoin (natSpine.{u} : SSet.{u}) Δ[0] ⟶ C)
    (n : ℕ) : stdSimplex.δ 1 ≫ spineConeLeg c n =
      spineVertex n ≫ simplicialJoinInl _ _ ≫ c := by
  unfold spineConeLeg
  rw [← Category.assoc, joinStdIso_edge_source, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc]

private theorem spineConeLeg_target {C : SSet.{u}} (c : simplicialJoin (natSpine.{u} : SSet.{u}) Δ[0] ⟶ C)
    (n : ℕ) : stdSimplex.δ 0 ≫ spineConeLeg c n = simplicialJoinInr _ _ ≫ c := by
  unfold spineConeLeg
  rw [← Category.assoc, joinStdIso_edge_target, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

private theorem spineConeCell_base {C : SSet.{u}} (c : simplicialJoin (natSpine.{u} : SSet.{u}) Δ[0] ⟶ C)
    (n : ℕ) : stdSimplex.δ (2 : Fin 3) ≫ spineConeCell c n =
      natSpineSucc n ≫ simplicialJoinInl _ _ ≫ c := by
  have h : stdSimplex.δ.{u} (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv = simplicialJoinInl _ _ := by
    apply (cancel_mono (simplicialJoinStdIso 1 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
    exact congrArg (stdSimplex.{u}.map) (show SimplexCategory.δ (2 : Fin 3) =
      AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ from by decide)
  unfold spineConeCell
  rw [← Category.assoc, h, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc]

private theorem joinStdIso_tetra_apex :
    simplicialJoinInr (Δ[1] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 1 1).hom =
      stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) := by
  rw [simplicialJoinStdIso_inr]
  change _ = SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
    SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 4))
  rw [← CategoryTheory.Functor.map_comp]
  exact congrArg (SSet.stdSimplex.{u}.map) (by decide)

private theorem joined_tetrahedron_left_face {C : SSet.{u}}
    (t : (Δ[3] : SSet.{u}) ⟶ C) (i : Fin 2) :
    simplicialJoinBifunctor.map (Prod.mkHom (stdSimplex.δ i) (𝟙 (Δ[1] : SSet.{u}))) ≫
      (simplicialJoinStdIso 1 1).hom ≫ t =
    (simplicialJoinStdIso 0 1).hom ≫ stdSimplex.δ (i.castLE (by decide) : Fin 4) ≫ t := by
  apply (cancel_epi (simplicialJoinStdIso 0 1).inv).1
  rw [Iso.inv_hom_id_assoc, ← Category.assoc (simplicialJoinStdIso 0 1).inv,
    ← joinStdIso_left_edge, Category.assoc, Iso.inv_hom_id_assoc]

private theorem joined_tetrahedron_right_face {C : SSet.{u}}
    (t : (Δ[3] : SSet.{u}) ⟶ C) (i : Fin 2) :
    simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.δ i)) ≫
      (simplicialJoinStdIso 1 1).hom ≫ t =
    (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.δ (i.natAdd 2) ≫ t := by
  apply (cancel_epi (simplicialJoinStdIso 1 0).inv).1
  rw [Iso.inv_hom_id_assoc, ← Category.assoc (simplicialJoinStdIso 1 0).inv,
    ← joinStdIso_right_edge, Category.assoc, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The countable spine comparison for a cone on repeated copies of the original
edge. The apex edge is the first leg of the given cone. -/
private theorem exists_natSpine_coherent_idempotent_comparison {C : SSet.{u}} [C.Quasicategory]
    {x : C _⦋0⦌} (e : Edge x x)
    (he : HasCoherentIdempotentTriangle (coherentRealizationEndomorphismPoint e)) :
    let e' : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm e.edge
    let p := natSpineDiagram (fun _ ↦ e') (fun _ ↦ (edgeMap_face e 0).trans (edgeMap_face e 1).symm)
    ∀ c : simplicialJoin (natSpine.{u} : SSet.{u}) Δ[0] ⟶ C,
      simplicialJoinInl _ _ ≫ c = p →
      ∃ (d : simplicialJoin (natSpine.{u} : SSet.{u}) Δ[0] ⟶ C)
        (f : simplicialJoin (natSpine.{u} : SSet.{u}) Δ[1] ⟶ C),
        simplicialJoinInl _ _ ≫ d = p ∧
        spineConeLeg d 0 = e' ∧
        simplicialJoinInr _ _ ≫ f = spineConeLeg c 0 ∧
        simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (natSpine.{u} : SSet.{u}))
          (stdSimplex.δ (0 : Fin 2))) ≫ f = c ∧
        simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (natSpine.{u} : SSet.{u}))
          (stdSimplex.δ (1 : Fin 2))) ≫ f = d := by
  intro e' p c hc
  let y := SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ c)
  have hsrc (n : ℕ) : stdSimplex.δ 1 ≫ spineConeLeg c n = SSet.const x := by
    rw [spineConeLeg_source, hc, spineVertex, Category.assoc, natSpineSucc_diagram]
    exact edgeMap_face e 1
  let φ (n : ℕ) : Edge x y := ⟨SSet.yonedaEquiv (spineConeLeg c n), by
    change C.δ (1 : Fin 2) (SSet.yonedaEquiv (spineConeLeg c n)) = x
    rw [← stdSimplex.yonedaEquiv_δ_comp, hsrc, SSet.yonedaEquiv_const], by
    change C.δ (0 : Fin 2) (SSet.yonedaEquiv (spineConeLeg c n)) = y
    rw [← stdSimplex.yonedaEquiv_δ_comp, spineConeLeg_target]⟩
  have φmap (n : ℕ) : SSet.yonedaEquiv.symm (φ n).edge = spineConeLeg c n :=
    Equiv.symm_apply_apply _ _
  obtain ⟨σ', τ, T, hσ', hτ, hT⟩ := exists_idempotent_comparison_tetrahedra e he φ
    (spineConeCell c) (fun n ↦ by rw [spineConeCell_base, hc, natSpineSucc_diagram])
    (fun n ↦ (spineCell_face c n 0).trans (φmap (n + 1)).symm)
    (fun n ↦ (spineCell_face c n 1).trans (φmap n).symm)
  obtain ⟨d, hd, hdcell⟩ := exists_natSpine_repeated_triangle_cone e' σ'
    ((edgeMap_face e 0).trans (edgeMap_face e 1).symm) hσ'
  let s (n : ℕ) := (simplicialJoinStdIso.{u} 1 1).hom ≫ T n
  have hsV (n : ℕ) : simplicialJoinInr _ _ ≫ s n = spineConeLeg c 0 := by
    dsimp only [s]
    rw [← Category.assoc, joinStdIso_tetra_apex, Category.assoc, hT n 0]
    exact (hτ (n + 1)).trans (φmap 0)
  have hdRight : simplicialJoinInr _ _ ≫ d = SSet.const x := by
    calc
      simplicialJoinInr _ _ ≫ d =
          simplicialJoinInr _ _ ≫
            simplicialJoinBifunctor.map (Prod.mkHom (natSpineSucc 0) (𝟙 (Δ[0] : SSet.{u}))) ≫ d := by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
      _ = stdSimplex.δ 0 ≫ e' := by
        rw [hdcell, ← Category.assoc, simplicialJoinStdIso_inr,
          show AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ =
              SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) from by decide,
          CategoryTheory.Functor.map_comp, Category.assoc]
        change stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ σ' = _
        rw [hσ' 0]
      _ = SSet.const x := edgeMap_face e 0
  obtain ⟨f, hf, hface⟩ := exists_natSpine_comparison_of_cells ![c,d] (spineConeLeg c 0) s hsV
    (fun i ↦ by
      fin_cases i
      · exact (spineConeLeg_target c 0).symm
      · exact hdRight.trans (hsrc 0).symm)
    (fun n ↦ by
      dsimp only [s]
      rw [joined_tetrahedron_left_face, joined_tetrahedron_left_face]
      rw [show ((0 : Fin 2).castLE (by decide) : Fin 4) = 0 from rfl,
        show ((1 : Fin 2).castLE (by decide) : Fin 4) = 1 from rfl, hT n 0, hT (n + 1) 1]
      rfl)
    (fun n i ↦ by
      dsimp only [s]
      rw [joined_tetrahedron_right_face]
      fin_cases i
      · change (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.δ (2 : Fin 4) ≫ T n =
          simplicialJoinBifunctor.map (Prod.mkHom (natSpineSucc n) (𝟙 (Δ[0] : SSet.{u}))) ≫ c
        rw [hT n 2]
        exact Iso.hom_inv_id_assoc _ _
      · change (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.δ (3 : Fin 4) ≫ T n =
          simplicialJoinBifunctor.map (Prod.mkHom (natSpineSucc n) (𝟙 (Δ[0] : SSet.{u}))) ≫ d
        rw [hT n 3, hdcell]
        rfl)
  have hdLeg : spineConeLeg d 0 = e' := by
    have hcell : spineConeCell d 0 = σ' := by
      rw [spineConeCell, hdcell, Iso.inv_hom_id_assoc]
    exact ((spineCell_face d 0 1).symm.trans (congrArg (stdSimplex.δ (1 : Fin 3) ≫ ·) hcell)).trans (hσ' 1)
  exact ⟨d, f, hd, hdLeg, hf, hface 0, hface 1⟩

private theorem joinStdIso_point_left_face :
    stdSimplex.δ.{u} (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
      simplicialJoinInr _ _ := by
  apply (cancel_mono (simplicialJoinStdIso 0 1).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
  exact congrArg (stdSimplex.{u}.map) (by decide)

private theorem joinStdIso_point_right_face (i : Fin 2) :
    stdSimplex.δ.{u} i.succ ≫ (simplicialJoinStdIso 0 1).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.δ i)) := by
  have h : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) =
      SimplexCategory.δ i.succ := by fin_cases i <;> decide
  have hn := joinStdIso_inv_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
  rw [h, CategoryTheory.Functor.map_id] at hn
  exact hn

private theorem join_edge_at_vertex_faces {K C : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ K)
    (g : simplicialJoin K Δ[1] ⟶ C) :
    let t := (simplicialJoinStdIso.{u} 0 1).inv ≫
      simplicialJoinBifunctor.map (Prod.mkHom v (𝟙 (Δ[1] : SSet.{u}))) ≫ g
    stdSimplex.δ (0 : Fin 3) ≫ t = simplicialJoinInr _ _ ≫ g ∧
    ∀ i : Fin 2, stdSimplex.δ i.succ ≫ t =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (Prod.mkHom v (𝟙 (Δ[0] : SSet.{u}))) ≫
        simplicialJoinBifunctor.map (Prod.mkHom (𝟙 K) (stdSimplex.δ i)) ≫ g := by
  intro t
  dsimp only [t]
  constructor
  · rw [← Category.assoc, joinStdIso_point_left_face, ← Category.assoc,
      simplicialJoinInr_naturality, Category.id_comp]
  · intro i
    rw [← Category.assoc, joinStdIso_point_right_face, Category.assoc]
    simp only [← Category.assoc (simplicialJoinBifunctor.map _), ← CategoryTheory.Functor.map_comp]
    congr 2

set_option backward.isDefEq.respectTransparency false in
/-- In a quasicategory with sequential colimits the given coherent idempotence
class splits the original edge, with both composition triangles literal. -/
theorem exists_retraction_of_coherent_idempotent_of_sequential_colimits
    {C : SSet.{u}} [C.Quasicategory]
    (hseq : ∀ p : nerve (ULift.{u} ℕ) ⟶ C,
      ∃ c : simplicialJoin (nerve (ULift.{u} ℕ)) (Δ[0] : SSet.{u}) ⟶ C,
        simplicialJoinInl _ _ ≫ c = p ∧ IsColimitDiagram c)
    {x : C _⦋0⦌} (e : Edge x x)
    (he : HasCoherentIdempotentTriangle (coherentRealizationEndomorphismPoint e)) :
    ∃ (y : C _⦋0⦌) (r : Edge x y) (i : Edge y x),
      Nonempty (Edge.CompStruct i r (Edge.id y)) ∧ Nonempty (Edge.CompStruct r i e) := by
  let e' := SSet.yonedaEquiv.symm e.edge
  let p := natSpineDiagram (fun _ ↦ e') (fun _ ↦ (edgeMap_face e 0).trans (edgeMap_face e 1).symm)
  obtain ⟨c, hc, hcol⟩ := exists_colimitDiagram_natSpine_of_sequential_colimits hseq p
  obtain ⟨d, f, hd, hdLeg, hf, hfc, hfd⟩ := exists_natSpine_coherent_idempotent_comparison e he c hc
  let c₀ := (simplicialUndercategoryVertexEquiv p).symm ⟨c, hc⟩
  let d₀ := (simplicialUndercategoryVertexEquiv p).symm ⟨d, hd⟩
  have hc₀ : (simplicialUndercategoryVertexEquiv p c₀).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hd₀ : (simplicialUndercategoryVertexEquiv p d₀).val = d :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hfBase : simplicialJoinInl _ _ ≫ f = p := by
    have hh := congrArg (simplicialJoinInl _ _ ≫ ·) hfc
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, hc] at hh
    exact hh
  let F := (simplicialUndercategoryHomEquiv p (Δ[1] : SSet.{u})).symm ⟨f, hfBase⟩
  have hF : (simplicialUndercategoryHomEquiv p Δ[1] F).val = f :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have Fface (j : Fin 2) :
      (simplicialUndercategoryVertexEquiv p (SSet.yonedaEquiv (stdSimplex.δ j ≫ F))).val =
        simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (natSpine.{u} : SSet.{u})) (stdSimplex.δ j)) ≫ f := by
    rw [simplicialUndercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply,
      simplicialUndercategoryHomEquiv_naturality, hF]
  let R : Edge d₀ c₀ := ⟨SSet.yonedaEquiv F, by
    change (simplicialUndercategory p).δ (1 : Fin 2) (SSet.yonedaEquiv F) = d₀
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply (simplicialUndercategoryVertexEquiv p).injective
    exact Subtype.ext ((Fface 1).trans (hfd.trans hd₀.symm)), by
    change (simplicialUndercategory p).δ (0 : Fin 2) (SSet.yonedaEquiv F) = c₀
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply (simplicialUndercategoryVertexEquiv p).injective
    exact Subtype.ext ((Fface 0).trans (hfc.trans hc₀.symm))⟩
  have hInit : IsInfinityColimit p c₀ :=
    (isInfinityColimit_iff_isColimitDiagram p c₀).2 (hc₀.symm ▸ hcol)
  obtain ⟨I, ⟨A⟩⟩ := exists_retraction_triangle_of_colimit_comparison hInit R
  let π := simplicialUndercategoryProjection p
  let y := π.app (op ⦋0⦌) c₀
  have rMap : SSet.yonedaEquiv.symm (R.map π).edge = spineConeLeg c 0 := by
    change SSet.yonedaEquiv.symm (π.app (op ⦋1⦌) (SSet.yonedaEquiv F)) = _
    rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply]
    rw [show π = simplicialUndercategoryProjection p from rfl,
      simplicialUndercategoryProjection_homEquiv, hF, hf]
  have rSrc : π.app (op ⦋0⦌) d₀ = x := by
    have hsrc : stdSimplex.δ 1 ≫ spineConeLeg c 0 = SSet.const x := by
      rw [spineConeLeg_source, hc, spineVertex, Category.assoc, natSpineSucc_diagram]
      exact edgeMap_face e 1
    apply SSet.yonedaEquiv.symm.injective
    rw [← (R.map π).src_eq, ← stdSimplex.δ_comp_yonedaEquiv_symm, rMap, hsrc]
    exact (SSet.yonedaEquiv_symm_zero x).symm
  let r : Edge x y := ⟨(R.map π).edge, (R.map π).src_eq.trans rSrc, (R.map π).tgt_eq⟩
  let i : Edge y x := ⟨(I.map π).edge, (I.map π).src_eq, (I.map π).tgt_eq.trans rSrc⟩
  have hRet : Nonempty (Edge.CompStruct i r (Edge.id y)) := by
    let A' := A.map π
    refine ⟨⟨A'.simplex, A'.d₂, A'.d₀, A'.d₁.trans ?_⟩⟩
    exact congrArg Edge.edge (Edge.map_id c₀ π)
  let J := SSet.yonedaEquiv.symm I.edge
  let g := (simplicialUndercategoryHomEquiv p Δ[1] J).val
  have hG (j : Fin 2) :
      simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (natSpine.{u} : SSet.{u})) (stdSimplex.δ j)) ≫ g =
        if j = 0 then d else c := by
    have hnat := simplicialUndercategoryHomEquiv_naturality p (stdSimplex.δ j) J
    fin_cases j
    · change _ = d
      have ht : stdSimplex.δ 0 ≫ J = SSet.yonedaEquiv.symm d₀ := by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, I.tgt_eq]
      exact hnat.symm.trans ((congrArg (fun k ↦ (simplicialUndercategoryHomEquiv p Δ[0] k).val) ht).trans ((simplicialUndercategoryVertexEquiv_apply_val p d₀).symm.trans hd₀))
    · change _ = c
      have hs : stdSimplex.δ 1 ≫ J = SSet.yonedaEquiv.symm c₀ := by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, I.src_eq]
      exact hnat.symm.trans ((congrArg (fun k ↦ (simplicialUndercategoryHomEquiv p Δ[0] k).val) hs).trans ((simplicialUndercategoryVertexEquiv_apply_val p c₀).symm.trans hc₀))
  let S := (simplicialJoinStdIso.{u} 0 1).inv ≫
    simplicialJoinBifunctor.map (Prod.mkHom (spineVertex 0) (𝟙 (Δ[1] : SSet.{u}))) ≫ g
  obtain ⟨S₀, S₁₂⟩ := join_edge_at_vertex_faces (spineVertex 0) g
  have Si : stdSimplex.δ 0 ≫ S = SSet.yonedaEquiv.symm i.edge := by
    change stdSimplex.δ 0 ≫ S = SSet.yonedaEquiv.symm (π.app (op ⦋1⦌) I.edge)
    rw [S₀, ← simplicialUndercategoryProjection_homEquiv p J, ← SSet.yonedaEquiv_symm_comp]
  have Se : stdSimplex.δ 1 ≫ S = e' := by
    change stdSimplex.δ (0 : Fin 2).succ ≫ _ = _
    rw [S₁₂ 0, hG 0]
    exact hdLeg
  have Sr : stdSimplex.δ 2 ≫ S = SSet.yonedaEquiv.symm r.edge := by
    change stdSimplex.δ (1 : Fin 2).succ ≫ _ = _
    rw [S₁₂ 1, hG 1]
    exact rMap.symm
  refine ⟨y, r, i, hRet, ⟨⟨SSet.yonedaEquiv S, ?_, ?_, ?_⟩⟩⟩
  · change C.δ (2 : Fin 3) (SSet.yonedaEquiv S) = r.edge
    rw [← stdSimplex.yonedaEquiv_δ_comp, Sr, Equiv.apply_symm_apply]
  · change C.δ (0 : Fin 3) (SSet.yonedaEquiv S) = i.edge
    rw [← stdSimplex.yonedaEquiv_δ_comp, Si, Equiv.apply_symm_apply]
  · change C.δ (1 : Fin 3) (SSet.yonedaEquiv S) = e.edge
    rw [← stdSimplex.yonedaEquiv_δ_comp, Se, Equiv.apply_symm_apply]

/-- HTT Proposition 4.4.5.20 for quasicategories admitting sequential
colimits, with the extension evaluated on the original edge. -/
theorem exists_idem_extension_iff_hasCoherentIdempotentTriangle_of_sequential_colimits
    {C : SSet.{u}} [C.Quasicategory]
    (hseq : ∀ p : nerve (ULift.{u} ℕ) ⟶ C,
      ∃ c : simplicialJoin (nerve (ULift.{u} ℕ)) (Δ[0] : SSet.{u}) ⟶ C,
        simplicialJoinInl _ _ ≫ c = p ∧ IsColimitDiagram c)
    {x : C _⦋0⦌} (e : Edge x x) :
    (∃ F : (Idem : SSet.{u}) ⟶ C,
      SSet.yonedaEquiv.symm (idemChainE 1) ≫ F = SSet.yonedaEquiv.symm e.edge) ↔
      HasCoherentIdempotentTriangle (coherentRealizationEndomorphismPoint e) := by
  refine ⟨hasCoherentIdempotentTriangle_of_idem_extension e, fun h ↦ ?_⟩
  obtain ⟨_, _, _, ⟨A⟩, ⟨B⟩⟩ := exists_retraction_of_coherent_idempotent_of_sequential_colimits hseq e h
  exact exists_idem_extension_of_retraction_triangles A B

end SequentialRetraction

set_option backward.isDefEq.respectTransparency false in
/-- An Idem extension in the ambient simplicial set descends to the full
subcategory containing the original loop, with its restriction still equal
to the prescribed edge. Idem has only one vertex. -/
theorem exists_idem_extension_of_fullSubcategory {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) {x : (fullSubcategory C P : SSet.{u}) _⦋0⦌}
    (e : Edge x x)
    (h : ∃ F : (Idem : SSet.{u}) ⟶ C, SSet.yonedaEquiv.symm (idemChainE 1) ≫ F =
      SSet.yonedaEquiv.symm e.edge ≫ (fullSubcategory C P).ι) :
    ∃ G : (Idem : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}),
      SSet.yonedaEquiv.symm (idemChainE 1) ≫ G = SSet.yonedaEquiv.symm e.edge := by
  obtain ⟨F, hF⟩ := h
  let i : (Δ[1] : SSet.{u}) ⟶ Idem := SSet.yonedaEquiv.symm (idemChainE 1)
  have hs : stdSimplex.δ 1 ≫ i ≫ F = SSet.const (X := Δ[0]) x.val := by
    rw [hF, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    rfl
  have hVert (v : (Idem : SSet.{u}) _⦋0⦌) : F.app (op ⦋0⦌) v = x.val := by
    have hv : SSet.yonedaEquiv (stdSimplex.δ 1 ≫ i) = v :=
      ComposableArrows.ext₀ (Subsingleton.elim _ _)
    have hv' := congrArg SSet.yonedaEquiv hs
    rw [← Category.assoc, SSet.yonedaEquiv_comp, hv, SSet.yonedaEquiv_const] at hv'
    exact hv'
  have hRange : Subcomplex.range F ≤ fullSubcategory C P :=
    range_le_fullSubcategory_of_vertices P F fun v ↦ by
      rw [hVert]
      exact (mem_fullSubcategory_obj_zero P x.val).1 x.property
  refine ⟨Subcomplex.lift F hRange, (cancel_mono (fullSubcategory C P).ι).1 ?_⟩
  rw [Category.assoc, Subcomplex.lift_ι]
  exact hF

section FullyFaithfulTransport

open MorphismProperty

private abbrev idemEdge : (Δ[1] : SSet.{u}) ⟶ Idem.{u} :=
  SSet.yonedaEquiv.symm (idemChainE 1)

private theorem idemEdge_app_eq {n : ℕ} (s t : (Δ[1] : SSet.{u}) _⦋n⦌)
    (h : idemEdge.app (op ⦋n⦌) s = idemEdge.app (op ⦋n⦌) t) (k : Fin (n + 1)) :
    s 0 = s k ↔ t 0 = t k := by
  have hm := CategoryTheory.Functor.congr_hom h
    (homOfLE (show (0 : Fin (n + 1)) ≤ k from Fin.zero_le k))
  change (if s 0 = s k then (1 : ULift.{u} WalkingIdempotentEnd) else ⟨.idempotent⟩) =
    eqToHom (rfl : SingleObj.star (ULift.{u} WalkingIdempotentEnd) = _) ≫
      (if t 0 = t k then (1 : ULift.{u} WalkingIdempotentEnd) else ⟨.idempotent⟩) ≫
      eqToHom (rfl : SingleObj.star (ULift.{u} WalkingIdempotentEnd) = _) at hm
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hm
  by_cases hs : s 0 = s k <;> by_cases ht : t 0 = t k <;> simp_all
  · exact WalkingIdempotentEnd.noConfusion (congrArg ULift.down hm)
  · exact WalkingIdempotentEnd.noConfusion (congrArg ULift.down hm)

private theorem loopMap_at_constant {C : SSet.{u}} {x : C _⦋0⦌} (e : Edge x x)
    (n : ℕ) (i : Fin 2) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋n⦌) (stdSimplex.const 1 i (op ⦋n⦌)) =
      (SSet.const (X := Δ[0]) x).app (op ⦋n⦌) (stdSimplex.const 0 0 (op ⦋n⦌)) := by
  have hi : (stdSimplex.δ i.rev).app (op ⦋n⦌) (stdSimplex.const 0 0 (op ⦋n⦌)) =
      stdSimplex.const 1 i (op ⦋n⦌) := by
    apply stdSimplex.ext
    intro k
    fin_cases i <;> rfl
  rw [← hi]
  have he := edgeMap_face e i.rev
  rw [show (if i.rev = 0 then x else x) = x from by split <;> rfl] at he
  exact congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ C ↦
    g.app (op ⦋n⦌) (stdSimplex.const 0 0 (op ⦋n⦌))) he

private theorem loopMap_eq_of_idemEdge_eq {C : SSet.{u}} {x : C _⦋0⦌} (e : Edge x x)
    (n : ℕ) (s t : (Δ[1] : SSet.{u}) _⦋n⦌)
    (h : idemEdge.app (op ⦋n⦌) s = idemEdge.app (op ⦋n⦌) t) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋n⦌) s = (SSet.yonedaEquiv.symm e.edge).app (op ⦋n⦌) t := by
  have hiff (k : Fin (n + 1)) := idemEdge_app_eq s t h k
  by_cases hst : s 0 = t 0
  · have heq : s = t := stdSimplex.ext _ _ fun k ↦ by
      have hh := hiff k
      rw [hst] at hh
      have hs := (s k).isLt
      have ht := (t k).isLt
      have h0 := (s 0).isLt
      by_cases h : t 0 = s k
      · exact h.symm.trans (hh.mp h)
      · have ht' := mt hh.mpr h
        have : (t 0).val < 2 := (t 0).isLt
        omega
    rw [heq]
  · have hconst (a b : (Δ[1] : SSet.{u}) _⦋n⦌) (hne : a 0 ≠ b 0)
        (ha : ∀ k, a 0 = a k ↔ b 0 = b k) : a = stdSimplex.const 1 (a 0) (op ⦋n⦌) := by
      apply stdSimplex.ext
      intro k
      change a k = a 0
      have h₁ := stdSimplex.monotone_apply a (Fin.zero_le k)
      have h₂ := stdSimplex.monotone_apply b (Fin.zero_le k)
      change a 0 ≤ a k at h₁
      change b 0 ≤ b k at h₂
      by_cases hab : a 0 < b 0
      · have hb : b 0 = b k := by omega
        exact ((ha k).mpr hb).symm
      · omega
    rw [show s = stdSimplex.const 1 (s 0) (op ⦋n⦌) from hconst s t hst hiff,
      show t = stdSimplex.const 1 (t 0) (op ⦋n⦌) from hconst t s (Ne.symm hst) (fun k ↦ (hiff k).symm),
      loopMap_at_constant, loopMap_at_constant]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_loopMap_on_idemEdge {C : SSet.{u}} {x : C _⦋0⦌} (e : Edge x x) :
    ∃ f : (Subcomplex.range idemEdge.{u} : SSet.{u}) ⟶ C,
      Subcomplex.toRange idemEdge ≫ f = SSet.yonedaEquiv.symm e.edge := by
  let B := Subcomplex.range idemEdge.{u}
  let l := SSet.yonedaEquiv.symm e.edge
  have hr (q : SimplexCategoryᵒᵖ) (s : (B : SSet.{u}).obj q) :
      ∃ t : (Δ[1] : SSet.{u}).obj q, idemEdge.app q t = s.val := s.property
  choose t ht using hr
  have agree (q : SimplexCategoryᵒᵖ) (a b : (Δ[1] : SSet.{u}).obj q)
      (h : idemEdge.app q a = idemEdge.app q b) : l.app q a = l.app q b := by
    obtain ⟨⟨n⟩⟩ := q
    exact loopMap_eq_of_idemEdge_eq e n a b h
  let g : (B : SSet.{u}) ⟶ C :=
    { app := fun q ↦ ↾fun s ↦ l.app q (t q s)
      naturality := fun q q' a ↦ by
        ext s
        change l.app q' (t q' (B.toSSet.map a s)) = C.map a (l.app q (t q s))
        rw [← l.naturality_apply]
        apply agree
        rw [ht, idemEdge.naturality_apply, ht]
        rfl }
  refine ⟨g, ?_⟩
  ext q s
  apply agree
  exact ht q ((Subcomplex.toRange idemEdge).app q s)

set_option backward.isDefEq.respectTransparency false in
/-- A fully faithful map of quasicategories reflects extensions to `Idem`
on the prescribed edge. -/
theorem exists_idem_extension_of_fullyFaithful_map {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) (hf : SimplicialMap.IsFullyFaithful f) {x : C _⦋0⦌} (e : Edge x x)
    (h : ∃ F : (Idem : SSet.{u}) ⟶ D,
      SSet.yonedaEquiv.symm (idemChainE 1) ≫ F = SSet.yonedaEquiv.symm (e.map f).edge) :
    ∃ F : (Idem : SSet.{u}) ⟶ C,
      SSet.yonedaEquiv.symm (idemChainE 1) ≫ F = SSet.yonedaEquiv.symm e.edge := by
  let P : ObjectProperty D.HomotopyCategory :=
    fun y ↦ SSet.HomotopyCategory.objEquiv y ∈ Set.range (f.app (op ⦋0⦌))
  let q := toFullVertexImage f
  have he : SSet.yonedaEquiv.symm (e.map q).edge ≫ (fullSubcategory D P).ι =
      SSet.yonedaEquiv.symm (e.map f).edge := by
    rw [SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm ((q ≫ (fullSubcategory D P).ι).app (op ⦋1⦌) e.edge) = _
    rw [toFullVertexImage_ι]
    rfl
  obtain ⟨F, hF⟩ := exists_idem_extension_of_fullSubcategory P (e.map q) (by
    rw [he]
    exact h)
  let W := factorizationData (monomorphisms SSet.{u}) trivialKanFibrations q
  let _ : Mono W.i := W.hi
  have hW : (monomorphisms SSet.{u}).rlp W.p := by
    rw [SSet.rlp_monomorphisms]
    exact W.hp
  have hcomp : SimplicialMap.IsCategoricalEquivalence (W.i ≫ W.p) := by
    rw [W.fac]
    exact (isCategoricalEquivalence_toFullVertexImage_iff f).2 hf
  have hi := (SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms hW).of_postcomp hcomp
  obtain ⟨r, hr⟩ := extends_of_mono_categoricalEquivalence W.i hi.categoricalEquivalences (𝟙 C)
  obtain ⟨b, hb⟩ := exists_loopMap_on_idemEdge e
  have hSquare : (b ≫ W.i) ≫ W.p = (Subcomplex.range idemEdge.{u}).ι ≫ F := by
    apply (cancel_epi (Subcomplex.toRange idemEdge)).1
    simp only [Category.assoc]
    rw [reassoc_of% hb, W.fac, ← Category.assoc (Subcomplex.toRange idemEdge), Subcomplex.toRange_ι]
    rw [hF, SSet.yonedaEquiv_symm_comp]
    rfl
  have sq : CommSq (b ≫ W.i) (Subcomplex.range idemEdge.{u}).ι W.p F := ⟨hSquare⟩
  obtain ⟨l⟩ := (hW _ (inferInstance : Mono (Subcomplex.range idemEdge.{u}).ι)).sq_hasLift sq |>.exists_lift
  refine ⟨l.l ≫ r, ?_⟩
  change idemEdge ≫ l.l ≫ r = _
  calc
    idemEdge ≫ l.l ≫ r =
        (Subcomplex.toRange idemEdge ≫ (Subcomplex.range idemEdge).ι) ≫ l.l ≫ r :=
      congrArg (fun k : (Δ[1] : SSet.{u}) ⟶ Idem.{u} ↦ k ≫ l.l ≫ r)
        (Subcomplex.toRange_ι idemEdge).symm
    _ = _ := by rw [Category.assoc, reassoc_of% l.fac_left, hr, Category.comp_id, hb]

/-- HTT Proposition 4.4.5.20 for a quasicategory admitting a fully faithful
map into a quasicategory with sequential colimits. -/
theorem exists_idem_extension_iff_hasCoherentIdempotentTriangle_of_fullyFaithful_map
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) (hf : SimplicialMap.IsFullyFaithful f)
    (hseq : ∀ p : nerve (ULift.{u} ℕ) ⟶ D,
      ∃ c : simplicialJoin (nerve (ULift.{u} ℕ)) (Δ[0] : SSet.{u}) ⟶ D,
        simplicialJoinInl _ _ ≫ c = p ∧ IsColimitDiagram c)
    {x : C _⦋0⦌} (e : Edge x x) :
    (∃ F : (Idem : SSet.{u}) ⟶ C,
      SSet.yonedaEquiv.symm (idemChainE 1) ≫ F = SSet.yonedaEquiv.symm e.edge) ↔
      HasCoherentIdempotentTriangle (coherentRealizationEndomorphismPoint e) := by
  refine ⟨hasCoherentIdempotentTriangle_of_idem_extension e, fun h ↦ ?_⟩
  exact exists_idem_extension_of_fullyFaithful_map f hf e
    ((exists_idem_extension_iff_hasCoherentIdempotentTriangle_of_sequential_colimits hseq (e.map f)).2
      (h.map f))

end FullyFaithfulTransport

/-! ### The realized triangle under a simplicial map -/

section TriangleImage

open CoherentNerveBoundaryFillers RealizedCoherentBoundary
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)

local notation "N" => simplicialNerveFunctor
local notation "adj" => coherentRealizationAdjunction

private theorem boundaryAdjunct_postcomp {A B : SmallSimplicialCategory.{u}} (G : A ⟶ B)
    {b : (∂Δ[2] : SSet.{u}) ⟶ (N).obj A} {b' : (∂Δ[2] : SSet.{u}) ⟶ (N).obj B}
    (hb : b ≫ (N).map G = b') : boundaryAdjunct b ≫ G = boundaryAdjunct b' := by
  rw [← (adj).homEquiv_naturality_right_symm, hb]

set_option backward.isDefEq.respectTransparency false in
private theorem endpointFiller_postcomp {A B : SmallSimplicialCategory.{u}} (G : A ⟶ B)
    {b : (∂Δ[2] : SSet.{u}) ⟶ (N).obj A} {b' : (∂Δ[2] : SSet.{u}) ⟶ (N).obj B}
    (hb : b ≫ (N).map G = b') (t : NerveFillers b) (t' : NerveFillers b')
    (ht : t.val ≫ (N).map G = t'.val) :
    let h (i : Fin 3) := congrArg (fun R : coherentRealization.obj (∂Δ[2] : SSet.{u}) ⟶ B ↦
      R.obj (boundaryVertex 1 i)) (boundaryAdjunct_postcomp G hb)
    (endpointFiller b t).val ≫ homMap G (h 0) (h 2) = (endpointFiller b' t').val := by
  dsimp only
  rw [endpointFiller_val, endpointFiller_val]
  let a := boundaryVertex.{u} 1 0
  let z := boundaryVertex.{u} 1 (Fin.last 2)
  let m := ((adj).homEquiv _ _).symm t.val
  let m' := ((adj).homEquiv _ _).symm t'.val
  have hm : m ≫ G = m' := by
    rw [← (adj).homEquiv_naturality_right_symm, ht]
  let h (i : Fin 3) := congrArg
    (fun R : coherentRealization.obj (∂Δ[2] : SSet.{u}) ⟶ B ↦ R.obj (boundaryVertex 1 i))
    (boundaryAdjunct_postcomp G hb)
  have ea := congrArg (fun R : coherentRealization.obj (∂Δ[2] : SSet.{u}) ⟶ A ↦ R.obj a)
    (adjunct_restrict b t)
  have ez := congrArg (fun R : coherentRealization.obj (∂Δ[2] : SSet.{u}) ⟶ A ↦ R.obj z)
    (adjunct_restrict b t)
  have ea' := congrArg (fun R : coherentRealization.obj (∂Δ[2] : SSet.{u}) ⟶ B ↦ R.obj a)
    (adjunct_restrict b' t')
  have ez' := congrArg (fun R : coherentRealization.obj (∂Δ[2] : SSet.{u}) ⟶ B ↦ R.obj z)
    (adjunct_restrict b' t')
  have hcomp := homMap_comp hm ea ez (h 0) (h 2) ea' ez'
  simpa only [homMap, Category.assoc] using congrArg ((simplexHomIso 1).inv ≫ ·) hcomp

private abbrev RealizationModel (C : SSet.{u}) :=
  cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)

private abbrev realizationModelMap {C D : SSet.{u}} (f : C ⟶ D) :
    RealizationModel C ⟶ RealizationModel D :=
  cgSingularEnrichmentFunctor.map (topologicalCoherentRealization.map f)

private abbrev modelUnit (C : SSet.{u}) :
    C ⟶ (N).obj (RealizationModel C) :=
  topologicalCoherentRealizationAdjunction.unit.app C

private theorem realizationUnit_postcomp {A C D : SSet.{u}} (s : A ⟶ C) (f : C ⟶ D) :
    (s ≫ modelUnit C) ≫ (N).map (realizationModelMap f) = (s ≫ f) ≫ modelUnit D := by
  rw [Category.assoc, Category.assoc]
  exact congrArg (s ≫ ·) (topologicalCoherentRealizationAdjunction.unit.naturality f).symm

private abbrev triangleInModel {C : SSet.{u}} (s : (Δ[2] : SSet.{u}) ⟶ C) :
    NerveFillers (((boundary 2).ι ≫ s) ≫ modelUnit C) :=
  ⟨s ≫ modelUnit C, (Category.assoc _ _ _).symm⟩

private theorem triangleBoundary_in_model_postcomp {C D : SSet.{u}}
    (s : (Δ[2] : SSet.{u}) ⟶ C) (f : C ⟶ D) :
    (((boundary 2).ι ≫ s) ≫ modelUnit C) ≫ (N).map (realizationModelMap f) =
      ((boundary 2).ι ≫ (s ≫ f)) ≫ modelUnit D := by
  rw [realizationUnit_postcomp, Category.assoc (boundary 2).ι]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- The endpoint mapping-space map induced by an actual simplicial map
on the coherent realization of a triangle, with the endpoints fixed. -/
@[no_expose] def coherentRealizationTriangleHomMap {C D : SSet.{u}}
    (s : (Δ[2] : SSet.{u}) ⟶ C) (f : C ⟶ D) :
    endpointHom (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C))
      (((boundary 2).ι ≫ s) ≫ topologicalCoherentRealizationAdjunction.unit.app C) ⟶
      endpointHom (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj D))
      (((boundary 2).ι ≫ (s ≫ f)) ≫ topologicalCoherentRealizationAdjunction.unit.app D) :=
  let h := boundaryAdjunct_postcomp (realizationModelMap f) (triangleBoundary_in_model_postcomp s f)
  homMap (realizationModelMap f)
    (congrArg (fun R : coherentRealization.obj (∂Δ[2] : SSet.{u}) ⟶ RealizationModel D ↦
      R.obj (boundaryVertex 1 0)) h)
    (congrArg (fun R : coherentRealization.obj (∂Δ[2] : SSet.{u}) ⟶ RealizationModel D ↦
      R.obj (boundaryVertex 1 2)) h)

/-- The mapping-space path of the triangle after coherent realization. -/
@[no_expose] def coherentRealizationTrianglePath {C : SSet.{u}}
    (s : (Δ[2] : SSet.{u}) ⟶ C) :
    (Δ[1] : SSet.{u}) ⟶
      endpointHom (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C))
        (((boundary 2).ι ≫ s) ≫ topologicalCoherentRealizationAdjunction.unit.app C) :=
  simplicialIntervalCubeIso.hom ≫ (endpointFiller _ (triangleInModel s)).val

set_option backward.isDefEq.respectTransparency false in
/-- The path of the actual image triangle equals the image of the original
path under the induced map of endpoint Homs. In particular, their classes
in the fundamental groupoid agree after transport of the endpoints. -/
theorem coherentRealizationTrianglePath_postcomp {C D : SSet.{u}}
    (s : (Δ[2] : SSet.{u}) ⟶ C) (f : C ⟶ D) :
    coherentRealizationTrianglePath s ≫ coherentRealizationTriangleHomMap s f =
      coherentRealizationTrianglePath (s ≫ f) := by
  exact (Category.assoc _ _ _).trans (congrArg (simplicialIntervalCubeIso.hom ≫ ·)
    (endpointFiller_postcomp (realizationModelMap f) (triangleBoundary_in_model_postcomp s f)
      (triangleInModel s) (triangleInModel (s ≫ f)) (realizationUnit_postcomp s f)))

set_option backward.isDefEq.respectTransparency false in
/-- The realized path is the same edge used to read off the class of the
triangle in the endpoint fundamental groupoid. -/
theorem coherentRealizationTrianglePath_eq {C : SSet.{u}}
    (s : (Δ[2] : SSet.{u}) ⟶ C) :
    coherentRealizationTrianglePath s =
      SSet.yonedaEquiv.symm (coherentNerveTriangleEdge
        (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C))
        (((boundary 2).ι ≫ s) ≫ topologicalCoherentRealizationAdjunction.unit.app C)
        ⟨s ≫ topologicalCoherentRealizationAdjunction.unit.app C, (Category.assoc _ _ _).symm⟩).edge := by
  exact (Equiv.symm_apply_apply _ _).symm

end TriangleImage

/-! ### The original presheaf enlargement -/

section PresheafEnlargement

open CategoryTheory.Limits

private abbrev L := SSet.uliftFunctor.{v, u}

private def convertIdem : WalkingIdempotent.{u} ⥤ WalkingIdempotent.{v} where
  obj _ := SingleObj.star _
  map f := ULift.up (show ULift.{u} WalkingIdempotentEnd from f).down
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem idemEqToHom {x y : WalkingIdempotent.{u}} (h : x = y) :
    (show ULift.{u} WalkingIdempotentEnd from eqToHom h) = 1 := by
  subst y
  rfl

private theorem convertIdemRoundTrip {n : ℕ}
    (a : ComposableArrows WalkingIdempotent.{u} n) :
    ((convertIdem.{v, u}.mapComposableArrows n).obj
      ((convertIdem.{u, v}.mapComposableArrows n).obj a)) = a := by
  apply ComposableArrows.ext (fun _ ↦ Subsingleton.elim _ _)
  intro i hi
  change (show ULift.{u} WalkingIdempotentEnd from a.map' i (i + 1)) = _
  simp only [SingleObj.comp_as_mul, idemEqToHom]
  let f : ULift.{u} WalkingIdempotentEnd := a.map' i (i + 1)
  exact ((mul_one (1 * f)).trans (one_mul f)).symm

private abbrev liftedIdemIso : L.{u, v}.obj (Idem : SSet.{u}) ≅ Idem.{max u v} :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun a ↦ (convertIdem.{u, max u v}.mapComposableArrows d.unop.len).obj a.down
      invFun := fun b ↦ ULift.up ((convertIdem.{max u v, u}.mapComposableArrows d.unop.len).obj b)
      left_inv := fun a ↦ by
        apply ULift.ext
        exact convertIdemRoundTrip.{u, max u v} a.down
      right_inv := fun b ↦
        convertIdemRoundTrip.{max u v, u} b })
    (by intros; rfl)

private abbrev U (n : ℕ) := uliftStdIso.{u, v} ⦋n⦌

private theorem liftFace {n : ℕ} (i : Fin (n + 2)) :
    (stdSimplex.δ i : (Δ[n] : SSet.{max u v}) ⟶ Δ[n + 1]) ≫ (U (n + 1)).inv =
      (U n).inv ≫ L.{u, v}.map (stdSimplex.δ i) := rfl

private theorem liftIdemEdge :
    (U.{u, v} 1).inv ≫ L.{u, v}.map (SSet.yonedaEquiv.symm (idemChainE.{u} 1)) ≫
        liftedIdemIso.{u, v}.hom = SSet.yonedaEquiv.symm (idemChainE.{max u v} 1) := by
  apply SSet.yonedaEquiv.injective
  exact ComposableArrows.ext₁ rfl rfl rfl

/-- The literal lift of the original endomorphism to the presheaf universe. -/
def idempotentEdgeULift {C : SSet.{u}} {x : C _⦋0⦌} (e : Edge x x) :
    (SSet.uliftFunctor.{v, u}.obj C).Edge (ULift.up x) (ULift.up x) :=
  ⟨ULift.up e.edge, congrArg ULift.up e.src_eq, congrArg ULift.up e.tgt_eq⟩

private theorem liftEdgeMap {C : SSet.{u}} {x : C _⦋0⦌} (e : Edge x x) :
    (U.{u, v} 1).inv ≫ L.{u, v}.map (SSet.yonedaEquiv.symm e.edge) =
      SSet.yonedaEquiv.symm (idempotentEdgeULift.{u, v} e).edge := by
  apply SSet.yonedaEquiv.injective
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A triangle and its coherence tetrahedron go to the actual lifted
simplices followed by the specified simplicial map. -/
theorem hasCoherentIdempotentTriangle_ulift_map
    {C : SSet.{u}} [C.Quasicategory] {D : SSet.{max u v}} [D.Quasicategory]
    (j : SSet.uliftFunctor.{v, u}.obj C ⟶ D) {x : C _⦋0⦌} (e : Edge x x)
    (h : HasCoherentIdempotentTriangle (coherentRealizationEndomorphismPoint e)) :
    HasCoherentIdempotentTriangle
      (coherentRealizationEndomorphismPoint ((idempotentEdgeULift.{u, v} e).map j)) := by
  obtain ⟨s, t, hs, ht⟩ := (hasCoherentIdempotentTriangle_iff_exists_tetrahedron e).1 h
  apply (hasCoherentIdempotentTriangle_iff_exists_tetrahedron _).2
  have restrict {n : ℕ} (i : Fin (n + 2)) (a : (Δ[n + 1] : SSet.{u}) ⟶ C) :
      stdSimplex.δ i ≫ ((U.{u, v} (n + 1)).inv ≫ L.map a) =
        (U n).inv ≫ L.map (stdSimplex.δ i ≫ a) := by
    rw [← Category.assoc, liftFace, Category.assoc, Functor.map_comp]
  refine ⟨((U 2).inv ≫ L.map s) ≫ j, ((U 3).inv ≫ L.map t) ≫ j, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [← Category.assoc, restrict, hs, liftEdgeMap, SSet.yonedaEquiv_symm_comp]
    rfl
  · rw [← Category.assoc, restrict, ht]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_idem_extension_of_ulift
    {C : SSet.{u}} {x : C _⦋0⦌} (e : Edge x x)
    {F : (Idem : SSet.{max u v}) ⟶ L.{u, v}.obj C}
    (hF : SSet.yonedaEquiv.symm (idemChainE 1) ≫ F =
      SSet.yonedaEquiv.symm (idempotentEdgeULift.{u, v} e).edge) :
    ∃ F : (Idem : SSet.{u}) ⟶ C,
      SSet.yonedaEquiv.symm (idemChainE 1) ≫ F = SSet.yonedaEquiv.symm e.edge := by
  let ff := fullyFaithfulSSetULift.{u, v}
  refine ⟨ff.preimage (liftedIdemIso.hom ≫ F), ff.map_injective ?_⟩
  rw [Functor.map_comp, ff.map_preimage]
  apply (cancel_epi (U.{u, v} 1).inv).1
  change (U.{u, v} 1).inv ≫ L.{u, v}.map (SSet.yonedaEquiv.symm (idemChainE.{u} 1)) ≫
    liftedIdemIso.{u, v}.hom ≫ F = (U 1).inv ≫ L.map (SSet.yonedaEquiv.symm e.edge)
  exact ((reassoc_of% liftIdemEdge.{u, v}) F).trans (hF.trans (liftEdgeMap e).symm)

set_option backward.isDefEq.respectTransparency false in
-- Recover full faithfulness using the literal identity in the original
-- classifier, at the value universe of the printed embedding.
private theorem originalYoneda_fullyFaithful {C : SSet.{u}} [C.Quasicategory] :
    SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C) := by
  let : (L.{u, u + 1}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (functorSimplicialSet ((L.{u, u + 1}).obj C.op) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  apply fullyFaithful_of_rightMap_geometric
  rintro ⟨x⟩ ⟨y⟩
  have he := simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (rlp_monomorphisms_printedYonedaSectionIdentityEvaluation x y))
  have hs := printedYonedaRightMappingToSections_geometric x y
  refine simplicialGeometricWeakEquivalences.of_postcomp _ _
    (simplicialGeometricWeakEquivalences.comp_mem _ _ hs he) ?_
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  rw [printedYonedaRightMappingToSections_value_comparison]
  exact originalRightMappingValueComparison_isIso x y

set_option backward.isDefEq.respectTransparency false in
/-- A coherent triangle for the actual Yoneda image yields an extension of
the original edge in the original universe. -/
theorem exists_idem_extension_of_printedYoneda_image
    {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌} (e : Edge x x)
    (h : HasCoherentIdempotentTriangle (coherentRealizationEndomorphismPoint
      ((idempotentEdgeULift.{u, u + 1} e).map (printedYonedaEmbedding C)))) :
    ∃ F : (Idem : SSet.{u}) ⟶ C,
      SSet.yonedaEquiv.symm (idemChainE 1) ≫ F = SSet.yonedaEquiv.symm e.edge := by
  let : (L.{u, u + 1}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (functorSimplicialSet ((L.{u, u + 1}).obj C.op) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨F, hF⟩ := (exists_idem_extension_iff_hasCoherentIdempotentTriangle_of_sequential_colimits
    (exists_sequentialColimit_presheaves (C := C))
    ((idempotentEdgeULift e).map (printedYonedaEmbedding C))).2 h
  obtain ⟨G, hG⟩ := exists_idem_extension_of_fullyFaithful_map (printedYonedaEmbedding C)
    originalYoneda_fullyFaithful (idempotentEdgeULift e) ⟨F, hF⟩
  exact exists_idem_extension_of_ulift e (F := G) hG

/-- Coherence of the original triangle is equivalent to coherence at the
actual Yoneda image of the lifted endomorphism. -/
theorem hasCoherentIdempotentTriangle_iff_printedYoneda_image
    {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌} (e : Edge x x) :
    HasCoherentIdempotentTriangle (coherentRealizationEndomorphismPoint e) ↔
      HasCoherentIdempotentTriangle (coherentRealizationEndomorphismPoint
        ((idempotentEdgeULift.{u, u + 1} e).map (printedYonedaEmbedding C))) :=
  ⟨hasCoherentIdempotentTriangle_ulift_map (printedYonedaEmbedding C) e,
    fun h ↦ hasCoherentIdempotentTriangle_of_idem_extension e
      (exists_idem_extension_of_printedYoneda_image e h)⟩

/-- **HTT Proposition 4.4.5.20.** An endomorphism of any quasicategory extends
to `Idem` exactly when its endomorphism mapping groupoid contains the coherent
triangle. The restriction of the extension is the given simplicial edge. -/
theorem exists_idem_extension_iff_hasCoherentIdempotentTriangle
    {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌} (e : Edge x x) :
    (∃ F : (Idem : SSet.{u}) ⟶ C,
      SSet.yonedaEquiv.symm (idemChainE 1) ≫ F = SSet.yonedaEquiv.symm e.edge) ↔
      HasCoherentIdempotentTriangle (coherentRealizationEndomorphismPoint e) :=
  ⟨hasCoherentIdempotentTriangle_of_idem_extension e,
    fun h ↦ exists_idem_extension_of_printedYoneda_image e
      ((hasCoherentIdempotentTriangle_iff_printedYoneda_image e).1 h)⟩

end PresheafEnlargement

end
end HigherToposTheory
