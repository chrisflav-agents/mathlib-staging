# Blueprint: existence of the Albanese variety (after Serre)

Goal: a formal proof of the existence of the Albanese variety of a variety over an algebraically
closed field, following

> J.-P. Serre, *Morphismes universels et variétés d'Albanese*, Séminaire Claude Chevalley 4
> (1958–59), *Variétés de Picard*, exposé 10. Also exposé 11 (*Morphismes universels et
> différentielles de troisième espèce*) for the generalized version.

Refs: taxis #734.

**About the references.** The sandbox this blueprint was written in could not reach Numdam, so
Serre's text could not be checked line by line. References are given as exposé and section
(`E10 §n`) for the arguments as they are usually cited, and every one of them is marked
*(check)*. Page numbers are left out on purpose; Serre's exposés are paginated `10-01`, `10-02`,
…, and the pages should be filled in by someone with the text in front of them. The mathematics
in the dependency graph below does not depend on the exact numbering. Where the plan uses a proof
that differs from Serre's, or where Serre's proof is not certain, the entry says so.

Status legend: **mathlib** (with the declaration name), **staging** (in this repository),
**partly** (the main ingredients exist; a short corollary is missing), **missing**.
Size estimates are lines of Lean for the missing part, assuming current mathlib (Dec 2026).

---

## 0. Serre's setting and how it maps to mathlib

Serre works with varieties in Weil's sense (as in FAC: irreducible, reduced, separated
algebraic varieties over an algebraically closed field `k`, with the Zariski topology on
closed points), with *rational maps* between them and with algebraic groups in the sense of
Chevalley and Rosenlicht. In scheme language (which is what mathlib has):

| Serre | here |
|---|---|
| variety over `k` | `X : Over (Spec (.of k))` with `IsIntegral X.left`, `IsSeparated X.hom`, `LocallyOfFiniteType X.hom` (see below for `QuasiCompact`). No bundled `Variety` in mathlib. Over an algebraically closed field "integral" and "geometrically integral" agree. |
| point of `X` | `k`-point `Spec k ⟶ X` over `k`; equivalently a closed point: `AlgebraicGeometry.pointEquivClosedPoint` (mathlib). |
| rational map `X → Y` | `Scheme.RationalMap X.left Y.left` (`X ⤏ Y`) with `RationalMap.IsOver X.hom Y.hom` (mathlib). |
| domain of definition | `Scheme.RationalMap.domain` (mathlib); for reduced source and separated target a rational map is represented on it, `Scheme.RationalMap.toPartialMap` (mathlib, Stacks 0A1Y). |
| algebraic group | `G : Over (Spec (.of k))` with `GrpObj G` (internal group object; mathlib). |
| abelian variety | `IsAbelianVariety G` (staging): proper and geometrically integral. |

The choice `GrpObj` on `Over (Spec k)` is the one mathlib already uses for group schemes
(`AlgebraicGeometry.isCommMonObj_of_isProper_of_geometricallyIntegral`,
`AlgebraicGeometry.smooth_of_grpObj`, `AlgebraicGeometry.hopfSpec`), so the plan reuses it.

Serre's varieties are also quasi-compact, but T below leaves `QuasiCompact` out: a rational map
only depends on its restriction to a dense (affine) open, so the statement for arbitrary `X`
follows from the quasi-compact case.

---

## 1. Definitions

**D1. Variety.** As in §0. *Status:* the predicates are in mathlib (`IsIntegral`,
`IsSeparated`, `LocallyOfFiniteType`, `GeometricallyIntegral`); no bundled structure. A bundled
`Variety k` is not needed for the main theorem and is deliberately not introduced yet.
*Ref:* E10 §1 (check); FAC for the notion.

**D2. Rational map over `k`.** *Status:* **mathlib** — `AlgebraicGeometry.Scheme.RationalMap`,
`Scheme.RationalMap.IsOver`, `Scheme.RationalMap.compHom`, `Scheme.RationalMap.comp`
(dominant first argument), `Scheme.RationalMap.domain`.

**D3. Group variety, abelian variety.** An abelian variety is a group variety that is complete
(proper). *Status:* **staging** — `AlgebraicGeometry.IsAbelianVariety`, on top of
mathlib's `GrpObj`. *Ref:* E10 §1 (check).

**D4. Translated homomorphism.** A morphism `h : A ⟶ B` of group varieties of the form
`h = φ + b` with `φ` a homomorphism and `b` a point of `B` (Serre's maps are "homomorphisms
up to translation"). *Status:* **staging** — `AlgebraicGeometry.IsTranslatedHom`,
using the group structure `CategoryTheory.Hom.monoid`/`CategoryTheory.Hom.group` on `A ⟶ B` and
`IsMonHom`. *Ref:* E10 §1 (check).

**D5. Universal morphism / Albanese map.** For a variety `X`, a rational map `α : X ⤏ A` to an
abelian variety is *universal* if every rational map `g : X ⤏ B` to an abelian variety factors
uniquely as `g = h ∘ α` with `h` a translated homomorphism. *Status:* **staging** —
`AlgebraicGeometry.IsAlbaneseMap`. *Ref:* E10 §1, general notion of "morphisme
universel" for a family of maps into commutative algebraic groups (check). Serre also defines
the variant with a base point (`α(x₀) = 0`, `h` a homomorphism); the two are equivalent once
every morphism of abelian varieties is known to be a translated homomorphism (L5), and this is
recorded as L13. D5 is only the right notion over an algebraically closed field, or when `X` has
a `k`-point: over a general field the universal object is a torsor under the Albanese variety
(`Alb¹`), e.g. for a genus one curve without rational points. This is why T assumes
`IsAlgClosed k`; the docstring of `IsAlbaneseMap` says so. Without a `k`-point, the universal
difference morphism `X ⊗ X ⟶ Alb⁰(X)` is **staging** (`AlgebraicGeometry.IsAlbaneseCocycle`,
stage 18, §7B TB2-diff).

**D6. Abelian subvariety generated by a map.** For `f : X ⤏ A`, the smallest abelian
subvariety `⟨f(X) − f(X)⟩ ⊆ A` containing all differences `f(x) − f(y)`; `f` *generates* `A`
if it is all of `A`. *Status:* **staging** (L7c): `AlgebraicGeometry.Over.generated g` for a
morphism `g : U ⟶ A` from a geometrically integral scheme of finite type, and
`generated (Over.partialMapHom φ)` for a partial `k`-map `φ`, which only depends on the rational
map (`Over.range_generatedι_partialMapHom_eq`). "`g` generates `A`" is `Over.IsGenerating g`
(**staging**, stage 9). *Ref:* E10 §2 (check).

**D7. Picard variety and dual abelian variety.** Only needed on the Picard route (§4).
*Status:* **missing**. mathlib has the Picard group of a ring (`CommRing.Pic`,
`Mathlib/RingTheory/PicardGroup.lean`) and sheaves of modules on schemes
(`Mathlib/AlgebraicGeometry/Modules/`), but no invertible sheaves on schemes, no `Pic` of a
scheme, no Picard functor or scheme, no dual abelian variety.

---

## 2. Main theorem

**T (Serre, Albanese).** Let `k` be algebraically closed and `X` a variety over `k`. Then there is
an abelian variety `A` and a rational map `α : X ⤏ A` over `k` with `IsAlbaneseMap X A α`.
It is unique up to unique isomorphism (L12, **staging**: `IsAlbaneseMap.iso`,
`IsAlbaneseMap.existsUnique_iso`).

Precise Lean statement (all names exist in the staging library; the statement is not in the
library since it has no proof yet):

```lean
theorem AlgebraicGeometry.exists_isAlbaneseMap {k : Type u} [Field k] [IsAlgClosed k]
    (X : Over (Spec (.of k))) [IsIntegral X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType X.hom] :
    ∃ (A : Over (Spec (.of k))) (_ : GrpObj A) (α : X.left.RationalMap A.left),
      IsAlbaneseMap X A α
```

*Ref:* E10 §3, "Théorème" on the existence of the Albanese variety (check numbering).

---

## 3. Lemmas and dependency graph

Each entry: statement — reference — dependencies — status — size of the missing part.

**L0. Smooth locus is dense.** `X` a variety over a perfect field: the smooth locus is a
dense open. — classical — — **mathlib**:
`AlgebraicGeometry.Scheme.Hom.dense_smoothLocus_of_perfectField`; for `X` geometrically reduced
over any field **staging** (stage 29):
`AlgebraicGeometry.Scheme.Hom.dense_smoothLocus_of_geometricallyReduced`. Lets us replace `X` by a
smooth dense open `U`, since rational maps out of `X` and out of `U` are the same
(`Scheme.Opens.birational_of_dense` and the `PartialIso` API in
`Mathlib/AlgebraicGeometry/Birational/`). Glue lemma "rational maps from `X` = rational maps from
a dense open `U`, over `k`": **partly**, ~150.

**L1. Abelian varieties are commutative.** — E10 §1 (check); Mumford §4 — — **mathlib**:
`AlgebraicGeometry.isCommMonObj_of_isProper_of_geometricallyIntegral`; instance
`IsAbelianVariety.isCommMonObj` (**staging**).

**L2. Abelian varieties are smooth, integral and separated.** — **mathlib** +
**staging**: `AlgebraicGeometry.smooth_of_grpObj`; instances `IsAbelianVariety.smooth`,
`IsAbelianVariety.isIntegral`, `IsAbelianVariety.isSeparated`.

**L2'. Base change, products.** Base change of an abelian variety along `Spec L ⟶ Spec K` is
one: `IsAbelianVariety.pullback` (**staging**). The product `A ⊗ B` of two abelian varieties,
with mathlib's product group structure `GrpObj.tensorObj.instTensorObj`, is one: **staging** —
instance `IsAbelianVariety.tensorObj`, using `GeometricallyReduced.comp` and
`GeometricallyIntegral.comp` (**staging**; composition of geometrically reduced/integral
morphisms, under flatness and finite-type hypotheses that hold over a field). Being an abelian
variety is invariant under isomorphism: `IsAbelianVariety.of_iso` (**staging**).

**L3. Global functions on a proper variety are constant.** `X` proper and integral over `k`
algebraically closed: `Γ(X, 𝒪_X) = k`. — classical — — **staging**:
`AlgebraicGeometry.isIso_appTop_of_universallyClosed` (the structure map `k → Γ(X, ⊤)` is an
isomorphism; only `IsIntegral X` and `UniversallyClosed`, no finiteness, are needed, via mathlib's
`isIntegral_appTop_of_universallyClosed` and `IsAlgClosed.ringHom_bijective_of_isIntegral`), and
the consequence `AlgebraicGeometry.exists_eq_comp_of_universallyClosed_of_isAffine`: a morphism
from such `X` to an affine scheme factors through `X ⟶ Spec k`; the variant
`exists_section_eq_comp_of_universallyClosed_of_isAffine` for `k`-morphisms gives a `k`-point.
The integrality of `k → Γ(X, ⊤)` for universally closed `X` is
`AlgebraicGeometry.isIntegral_ΓSpecIso_inv_comp_appTop` (**staging**, over any base ring).
Not done: the version for geometrically integral `X` over an arbitrary field. There `Γ(X, 𝒪_X)`
is a finite field extension of `k` (mathlib), and showing that it is `k` needs, for example, flat
base change `Γ(X_{k̄}, 𝒪) = Γ(X, 𝒪) ⊗_k k̄`, which mathlib does not seem to have. T assumes `k`
algebraically closed, so it does not need this version.

**L4. Rigidity lemma.** `X` proper variety, `Y`, `Z` varieties, `f : X × Y ⟶ Z` with
`f(X × {y₀})` a point. Then `f` factors through the projection to `Y`. — Mumford, *Abelian
varieties*, §4; Serre uses the corresponding statement from the theory of abelian varieties
(Weil, Lang) (check) — L3, closedness of images of proper maps (mathlib: `IsProper`,
`UniversallyClosed`), points/closed points (mathlib: `pointEquivClosedPoint`,
`ext_of_apply_eq`) — **staging**, in `Over (Spec k)` with `X × Y = X ⊗ Y`, `k` algebraically
closed, `X` proper and geometrically integral, `Y` integral and locally of finite type, `Z`
separated and locally of finite type, and the hypothesis
`lift (𝟙 X) (toUnit X ≫ y₀) ≫ f = toUnit X ≫ z₀` for `k`-points `y₀`, `z₀`:
`AlgebraicGeometry.eq_snd_comp_of_comp_eq_toUnit_comp` (`f(x, y) = f(x₀, y)` for any `k`-point
`x₀` of `X`) and `AlgebraicGeometry.exists_eq_snd_comp_of_comp_eq_toUnit_comp` (`f` factors
through `snd X Y`). Supporting lemma: `range_lift_id_toUnit_comp_left_eq_preimage` (the fibre of
`X ⊗ Y` over an `S`-point `y` is the image of `x ↦ (x, y)`, over any base scheme `S`). These are
exactly the hypotheses L5 needs for `f : A ⊗ A ⟶ B` with `A` an abelian variety and `B` a
separated group scheme locally of finite type.

**L5. Morphisms of abelian varieties are translated homomorphisms.** Every `h : A ⟶ B` is
`IsTranslatedHom h`; in particular a morphism sending `0 ↦ 0` is a homomorphism. — E10 §1
(check); Mumford §4 Cor. 1 — L4 (L1 for `homMulEquiv`) — **staging**, over an algebraically
closed field `k`, for `A` an abelian variety and `B` any separated group scheme locally of finite
type (not necessarily commutative): `AlgebraicGeometry.IsAbelianVariety.isMonHom_of_one_comp`
(rigidity applied to `(x, y) ↦ h(x + y) · h(y)⁻¹ · h(x)⁻¹`, as in Mumford),
`IsAbelianVariety.isMonHom_iff_one_comp`, `IsAbelianVariety.isTranslatedHom`. Consequences: for
commutative `B` the homomorphisms form a commutative group `IsAbelianVariety.homSubgroup A B`
(a subgroup of the commutative group `A ⟶ B`, mathlib's `CategoryTheory.Hom.commGroup`), and for
abelian varieties `A`, `B`, `IsAbelianVariety.homMulEquiv` identifies `A ⟶ B` with
`homSubgroup A B × B(k)`, `h ↦ (h − h(0), h(0))` (**staging**). The formal half does not need L5
and is **staging**: translated homomorphisms contain identities, homomorphisms, constant maps,
the projections of a product and the translations `AlgebraicGeometry.translationIso b`, and are
closed under composition and pairing (`IsTranslatedHom.id`, `.of_isMonHom`, `.const`, `.fst`,
`.snd`, `.translationIso_hom`, `.comp`, `.lift`).

**L6. Weil's extension theorem.** A rational map from a smooth variety to an abelian variety is
a morphism. — E10 §2 (check), citing Weil (*Variétés abéliennes et courbes algébriques*,
§II, Thm. 6) — L0, L7a, L7b — **missing**, ~4000–5000 (revised up, see L6b). Ingredients:
- **L6a.** A rational map from a normal variety to a proper variety is defined at every point
  of codimension 1 (valuative criterion at the DVR `𝒪_{X,x}`). mathlib has the valuative
  criterion (`AlgebraicGeometry.ValuativeCriterion`, `UniversallyClosed.eq_valuativeCriterion`)
  and normality of schemes (`Mathlib/AlgebraicGeometry/Normalization.lean`); missing: codim 1
  points of a normal noetherian scheme have DVR local rings (Serre's criterion R1), ~600.
- **L6b.** For a rational map from a smooth variety to a group variety the locus of
  indeterminacy is empty or of pure codimension 1 (Weil's argument with
  `(x, y) ↦ f(x) − f(y)` and the factoriality of regular local rings). mathlib has
  `IsRegularLocalRing` (`Mathlib/RingTheory/RegularLocalRing/Defs.lean`) but **not**
  "regular local rings are UFDs" (Auslander–Buchsbaum), not even "regular local rings are
  domains", and not Serre's homological characterisation of regularity, which
  Auslander–Buchsbaum needs (mathlib does have projective dimension). Revised estimate:
  ~3000–4000 for L6b together with the divisor argument (Weil divisors exist:
  `AlgebraicGeometry.AlgebraicCycle`, `IsWeilDivisor`); the earlier ~1500 was too optimistic.
- **Open question: is L6b needed for T?** T is stated for rational maps. Steps L7c–L11 can be
  run with rational maps and closures of images of rational maps, and route D (L8) only uses
  the codimension-1 statement L6a. As far as we can see, full Weil extension is needed only
  for statements about morphisms such as L14. If this holds up, T avoids L6b, the second most
  expensive node; this has to be checked against Serre's text before L6b is started.
- **L6c.** Extension from the domain of definition: once the domain is everything, the rational
  map comes from a morphism. — **staging**:
  `Scheme.RationalMap.exists_hom_toRationalMap_eq_iff`, `Scheme.RationalMap.toHom`,
  `Scheme.Hom.toRationalMap_injective` (morphisms from reduced to separated schemes are
  determined by their rational maps), `Scheme.Hom.domain_toRationalMap`.

**L7. Images and abelian subvarieties.**
- **L7a.** Images of morphisms of varieties are constructible (Chevalley) — **mathlib**
  (`Mathlib/RingTheory/Spectrum/Prime/Chevalley.lean`, scheme version in
  `Mathlib/AlgebraicGeometry/Morphisms/FinitePresentation.lean`).
- **L7b.** The image of a homomorphism of abelian varieties is an abelian subvariety (closed,
  since proper; reduced closed subgroup) — **staging**, over an arbitrary field `K`, in the new
  file `MathlibStaging/AlgebraicGeometry/Group/Image.lean`. For `φ : A ⟶ B` over `S`, the
  scheme-theoretic image as a scheme over `S` is `Over.image φ`, with the closed immersion
  `Over.imageι φ` and `Over.toImage φ` composing to `φ`. For a homomorphism `φ` of group schemes
  over `K`, `Over.image.grpObj` restricts the group law of `B` to the image, and `Over.imageι φ`,
  `Over.toImage φ` are homomorphisms. For a homomorphism of abelian varieties,
  `Over.image.isAbelianVariety` says that the image is an abelian variety; in particular it is
  proper and integral. Ingredients:
  1. Factoring through a closed immersion. If `p ≫ f` factors through a closed immersion `i` for
     a scheme-theoretically dominant `p`, then `i.ker ≤ f.ker`
     (`IsClosedImmersion.ker_le_ker_of_comp_eq`), so `f` factors through `i` by
     `IsClosedImmersion.lift`. This is the only factorisation criterion the construction uses.
     `Scheme.Hom.toImage` is scheme-theoretically dominant for quasi-compact morphisms
     (`Scheme.Hom.isSchemeTheoreticallyDominant_toImage`). The library also contains the
     criterion for reduced sources (`IsClosedImmersion.ker_le_ker_of_range_subset`: if the range
     of a quasi-compact morphism from a reduced scheme lies in the range of `i`, then
     `i.ker ≤ f.ker`), but L7b does not use it.
  2. Reducedness of `I ⊗ I` is **not needed**. Over a field every scheme is flat, so the base
     changes `toImage φ ▷ I` and `A ◁ toImage φ` are scheme-theoretically dominant (mathlib:
     `IsSchemeTheoreticallyDominant.of_isPullback`; whiskering in `Over S` is a base change:
     `Over.isPullback_whiskerRight_left`, `Over.isPullback_whiskerLeft_left`), and so is
     `toImage φ ⊗ toImage φ`. Hence the plan's step "reduced and locally of finite type over a
     perfect field implies geometrically reduced" is not used. That statement is still missing in
     mathlib.
  3. The group law: `(ι ⊗ ι) ≫ μ[B]` and `ι ≫ ι[B]` factor through `ι` by (1), as their
     precompositions with `toImage φ ⊗ toImage φ` and `toImage φ` equal `μ[A] ≫ φ` and
     `ι[A] ≫ φ`; the unit is `η[A] ≫ toImage φ`. The axioms hold because `ι` is a monomorphism
     (`GrpObj.ofMono`, mirror of `CategoryTheory/Monoidal/Cartesian/Grp.lean`). For a proper `φ`
     the range is closed, so `toImage φ` is surjective (`Scheme.Hom.surjective_toImage`, via
     `Scheme.Hom.range_imageι_of_isClosed`), and surjectivity is stable under base change, so
     `toImage φ ⊗ toImage φ` is surjective (`Over.surjective_toImage_tensorHom`). With (2) the
     group law needs only dominance, not surjectivity.
  4. `I` is an abelian variety: proper as a closed immersion into the proper `B`, and
     geometrically integral because over a field the target of a quasi-compact
     scheme-theoretically dominant morphism is geometrically reduced, irreducible, or integral if
     the source is (`GeometricallyReduced.of_isSchemeTheoreticallyDominant`,
     `GeometricallyIrreducible.of_isSchemeTheoreticallyDominant`,
     `GeometricallyIntegral.of_isSchemeTheoreticallyDominant`): the base change of
     `toImage φ` to any field is again scheme-theoretically dominant. So the plan's step
     "irreducible over a separably closed field implies geometrically irreducible" is not needed
     either (it is still missing in mathlib), and `K` need not be algebraically closed.
  Earlier ingredients: the image of a quasi-compact morphism from a reduced scheme is reduced
  (`Scheme.Hom.isReduced_image`, via `TopCat.Presheaf.isReduced_stalk` in the mirror of
  `AlgebraicGeometry/Properties.lean`), and its underlying set is the closure of the range
  (`Scheme.Hom.range_imageι`), so the range itself for a proper morphism
  (`Scheme.Hom.range_imageι_of_isClosed`).
- **L7c.** For `f : X ⤏ A`, the subvariety generated (D6) is the closure of the image of the
  rational map `X²ⁿ ⤏ A`, `(x_i, y_i) ↦ Σ f(x_i) − Σ f(y_i)` for `n ≥ dim A`; equivalently, if
  `f(x₀) = 0`, the closure of the image of `(f(X) ∪ −f(X))ⁿ` under addition. Since `f` is only a
  rational map, "image" means the closure of the image of a representative on a dense open. In
  particular it is an abelian subvariety. — E10 §2 (check); Lang, *Abelian varieties*, II §1 —
  L7a, L7b, L7d, L7e — **staging**, sorry-free, over any field, new file
  `AlgebraicGeometry/Group/Generated.lean`. For a morphism `g : U ⟶ A` over `k` from a
  geometrically integral scheme `U` of finite type over `k`:
  1. `Over.diffHom g : U ⊗ U ⟶ A` is `(x, y) ↦ g x − g y`, and `Over.sumDiffHom g n` is the
     morphism `Wₙ = (U ⊗ U)ⁿ⁺¹ ⟶ A`, `(x_i, y_i) ↦ Σ (g x_i − g y_i)`, written
     multiplicatively. The `Wₙ` are geometrically integral of finite type (products of such
     schemes are, over a field).
  2. Let `Zₙ` be the scheme-theoretic image of `sumDiffHom g n`. Its underlying set is an
     irreducible closed subset of `A` (`Over.imageIrreducibleCloseds`), and these increase
     (`Over.monotone_imageIrreducibleCloseds`): `sumDiffHom g n` factors through `Zₙ₊₁`
     because its precomposition with the scheme-theoretically dominant projection
     `Wₙ ⊗ U ⟶ Wₙ` does (diagonal in the last factor). By L7d(4) they stabilise; let
     `N = Over.generatedIndex g` be the first index with `Z_N = Z_{N+1}`. Before `N` the chain
     grows strictly, so its heights grow, and `N + dim Z₀ ≤ dim A`
     (`Over.generatedIndex_add_le`, hence `Over.generatedIndex_le`, via
     `IrreducibleCloseds.topologicalKrullDim_eq_height`, L7d(3)).
  3. `Over.generated g := Z_N`, with the closed immersion `Over.generatedι g`. The group law
     restricts to it (`Over.generated.grpObj`) without any reducedness of `Z_N ⊗ Z_N`, by
     repeated use of L7b(1): `sumDiffHom g (N + 1)` factors through `Z_N` (same underlying set,
     reduced source); so does `(z, x, y) ↦ z + g x − g y` on `Z_N ⊗ U ⊗ U` (precompose with
     the flat base change of `W_N ⟶ Z_N`), hence by induction `(z, w) ↦ z + sumDiffHom g m w` on
     `Z_N ⊗ Wₘ` for every `m`, hence the multiplication on `Z_N ⊗ Z_N` (precompose with
     `Z_N ◁ (W_N ⟶ Z_N)`). The inverse comes from swapping the pairs in `W_N`, the unit from
     the diagonal `U ⟶ W_N` and the scheme-theoretically dominant `U ⟶ Spec k`. `Z_N` is an
     abelian variety (`Over.generated.isAbelianVariety`), contains all `g x − g y`
     (`Over.range_diffHom_subset`), and is contained in every abelian subvariety that does
     (`Over.range_generatedι_subset`, via `Over.range_sumDiffHom_subset`); scheme-theoretically,
     `generatedι g` factors through the closed immersion of such an abelian subvariety
     (`Over.exists_comp_eq_generatedι`, stage 9).
  4. Precomposing `g` with a dominant morphism, e.g. restricting it to a nonempty open
     subscheme, does not change `generated g` (`Over.range_generatedι_comp`: the differences of
     the composite are dense). For a
     partial `k`-map `φ` from a geometrically integral `X` of finite type over `k`,
     `Over.partialMapHom φ` is `φ` as a morphism over `k` from its domain of definition, which
     is geometrically integral (`GeometricallyIntegral.comp_of_isOpenImmersion`, mirror
     `Geometrically/Integral.lean`); so `generated (partialMapHom φ)` is the abelian subvariety
     generated by the rational map of `φ`, and it only depends on that rational map
     (`Over.range_generatedι_partialMapHom_eq`).
  Taking the reduced induced closed subscheme of a closed subset `Z` with `Z + Z ⊆ Z` and
  `−Z ⊆ Z` instead would not work over an imperfect field: if `Z_{k̄}` is an abelian subvariety
  defined only over a purely inseparable extension, then `Z_red` is not geometrically reduced,
  `Z_red ×_k Z_red` is not reduced, and `μ` need not factor through it. Not done: a rational-map
  level definition (choosing a representative, e.g. `RationalMap.representative`), and the
  description of `generated g` as a single closure of an image of `X²ⁿ` for every `n ≥ dim A`
  (only `n = N` is used).
- **L7d. Dimension theory of varieties.** — **staging**, sorry-free. What mathlib has:
  `topologicalKrullDim`, `ringKrullDim`, `PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim`,
  Noether normalisation (`exists_integral_inj_algHom_of_fg`),
  `MvPolynomial.ringKrullDim_of_isNoetherianRing`, transcendence degree (`Algebra.trdeg`,
  `trdeg_add_eq`, `MvPolynomial.trdeg_of_isDomain`), going up and incomparability
  (`Ideal.exists_ltSeries_of_hasGoingUp`, `Ideal.IsIntegral.under_lt_under`). What was
  missing and is now in the staging library:
  1. Integral extensions (new file `RingTheory/KrullDimension/Integral.lean`):
     `ringKrullDim_le_of_isIntegral`; `ringKrullDim_le_of_hasGoingUp` for injective maps with
     going up, which lifts chains of primes by mathlib's `Ideal.exists_ltSeries_of_hasGoingUp`
     starting from a prime over a minimal prime; and so `ringKrullDim_eq_of_isIntegral` for
     injective integral maps (`Algebra.HasGoingUp.of_isIntegral`).
  2. Finitely generated algebras over a field `k` (new file
     `RingTheory/KrullDimension/FiniteType.lean`): universe-polymorphic `dim A = s` for a
     Noether normalisation `k[X₁, …, Xₛ] → A`
     (`Algebra.FiniteType.ringKrullDim_eq_of_injective_of_isIntegral`), so `A` has finite
     dimension (`Algebra.FiniteType.finiteRingKrullDim`); for domains
     `dim A = trdeg_k A` (`Algebra.FiniteType.ringKrullDim_eq_trdeg`); and
     `dim (A ⊗[k] B) = dim A + dim B` (`Algebra.FiniteType.ringKrullDim_tensorProduct`, using
     `Algebra.TensorProduct.isIntegral_map` in the `IntegralClosure/Algebra/Basic` mirror).
  3. Topology (mirror `Topology/KrullDimension.lean`, with helpers in the mirrors
     `Topology/Irreducible.lean` and `Topology/Sets/Closeds.lean`): the dimension of an
     irreducible closed subset is its height among irreducible closed subsets
     (`IrreducibleCloseds.topologicalKrullDim_eq_height`), so it is strictly monotone in finite
     dimension (`IrreducibleCloseds.topologicalKrullDim_lt_of_lt`); nested irreducible closed
     subsets of the same finite dimension are equal
     (`IrreducibleCloseds.eq_of_le_of_topologicalKrullDim_le`,
     `IsIrreducible.eq_univ_of_topologicalKrullDim_le`); ascending chains of irreducible closed
     subsets stabilise in finite dimension
     (`IrreducibleCloseds.wellFoundedGT_of_topologicalKrullDim_ne_top`); the dimension of a
     space is the supremum over an open cover (`topologicalKrullDim_eq_iSup_of_iSup_eq_top`).
  4. Schemes (new file `AlgebraicGeometry/Dimension.lean`), for `X` integral and locally of
     finite type over `k` with structure morphism `p`: an affine open has the dimension of its
     sections (`IsAffineOpen.topologicalKrullDim_eq`, any scheme); `dim X = trdeg_k k(X)`
     (`topologicalKrullDim_eq_trdeg`, and for nonempty affine opens
     `IsAffineOpen.ringKrullDim_eq_trdeg`, `IsAffineOpen.topologicalKrullDim_eq_trdeg`), and
     every nonempty affine open has dimension `dim X` (`topologicalKrullDim_eq_of_isAffineOpen`);
     `dim X` is finite (`topologicalKrullDim_ne_top`);
     an irreducible closed subset of dimension `dim X` is `X`
     (`eq_univ_of_topologicalKrullDim_le`); ascending chains of irreducible closed subsets
     stabilise (`wellFoundedGT_irreducibleCloseds`); a dominant morphism `X ⟶ Y` of such
     schemes over `k` has `dim Y ≤ dim X` (`topologicalKrullDim_le_of_isDominant`; the map
     `Γ(Y, V) ⟶ Γ(X, U)` is injective by `Scheme.Hom.appLE_injective_of_isDominant`, in the
     mirror `Morphisms/SchemeTheoreticallyDominant.lean`).
     The `k`-algebra structures on sections and on the function field are
     `Scheme.Hom.sectionsAlgebra` and `Scheme.Hom.functionFieldAlgebra`.
  5. Products (`AlgebraicGeometry/Dimension.lean`): for `X`, `Y` integral and locally of finite
     type over `k`, `dim (X ×_k Y) = dim X + dim Y` (`topologicalKrullDim_pullback`; the fibre
     product need not be integral). The dimension of a scheme is the supremum over an open cover
     (`Scheme.OpenCover.topologicalKrullDim_eq_iSup`); cover `X ×_k Y` by the fibre products
     `Uᵢ ×_k Vⱼ` of the affine covers (`Scheme.Pullback.openCoverOfLeftRight`); for nonempty
     affine `U`, `V`, `U ×_k V ≅ Spec (Γ(U) ⊗[k] Γ(V))` (`pullbackSpecIso`) has dimension
     `dim U + dim V` by (2) (`topologicalKrullDim_pullback_of_isAffine`), and a nonempty affine
     scheme openly immersed in `X` has dimension `dim X`
     (`topologicalKrullDim_eq_of_isOpenImmersion`). Pieces with an empty factor are empty and
     have dimension `⊥` (`topologicalKrullDim_eq_bot_of_isEmpty`), so they do not contribute.
  Still missing, not needed so far: dimension of fibres, and `dim Z < dim X` for proper closed
  subvarieties phrased via codimension.
- **L7e. Abelian subvarieties.** — **staging**, new file
  `AlgebraicGeometry/Group/AbelianSubvariety.lean`, over any field. Abelian subvarieties of `B`
  are represented by homomorphisms `φ : A ⟶ B` of abelian varieties, via their images (L7b).
  The range as an irreducible closed subset (`IsAbelianVariety.rangeIrreducibleCloseds`), with
  the dimension of the image (`IsAbelianVariety.topologicalKrullDim_image_eq`); the image of a
  homomorphism has at most the dimension of the source
  (`IsAbelianVariety.topologicalKrullDim_image_le`) and of the target
  (`IsAbelianVariety.topologicalKrullDim_image_le_target`); products have the sum of the
  dimensions (`IsAbelianVariety.topologicalKrullDim_tensorObj`, from L7d(5)); nested abelian
  subvarieties of the same
  dimension are equal (`IsAbelianVariety.range_eq_of_range_subset`); ascending chains stabilise
  (`IsAbelianVariety.exists_range_eq_of_monotone`). Sums: for homomorphisms `φᵢ : Aᵢ ⟶ B` to a
  commutative `B`, `IsAbelianVariety.sumHom φ₁ φ₂ : A₁ ⊗ A₂ ⟶ B`, `(x, y) ↦ φ₁ x * φ₂ y` (that is,
  `fst ≫ φ₁ * snd ≫ φ₂` in the monoid `A₁ ⊗ A₂ ⟶ B`, `IsAbelianVariety.sumHom_eq_mul`), is a
  homomorphism; its image is an abelian variety (L2', L7b) containing both ranges
  (`IsAbelianVariety.range_subset_range_sumHom_left`, `_right`), and it is the smallest such:
  if both ranges lie in the range of a homomorphism `ψ`, so does the range of the sum
  (`IsAbelianVariety.range_sumHom_subset`; each `φᵢ` factors through the image of `ψ` by
  `IsClosedImmersion.ker_le_ker_of_range_subset` and `Over.imageLift`, and the group law of the
  image is compatible with `Over.imageι ψ`).

**L8. Bound on dimensions.** There is `N(X)` such that `dim A ≤ N(X)` for every abelian variety
`A` generated by a rational map `X ⤏ A`. — E10 §3 (check). This is the heart of Serre's
existence proof and the step whose proof decides the route. Since stage 10 it is the **only**
geometric input still missing for morphisms: `Over.exists_isAlbaneseHom_iff` (**staging**) says
that `X` has an Albanese morphism exactly when this bound holds for morphisms `X ⟶ A`.
*Status after stage 12:* in characteristic 0 the bound is **staging** for every `X` whose
differentials regular at every point form a finite-dimensional space
(`Over.exists_isAlbaneseHom_of_finiteDimensional_regularForms`, file
`AlgebraicGeometry/Group/GeneratedDifferential.lean`): for generating `g : X ⟶ B`,
`dim B = dim_k V(g)` (sub-target (ii) below) and `V(g) ⊆ Ω¹_reg(X)`. What remains for L8 is
exactly the finiteness `dim_k Ω¹_reg(X) < ∞`, i.e. a bound on `V(g)` independent of `g`; see
"What remains for L8" after sub-target (iii).
- **Route D (differentials).** Pull back invariant 1-forms: if `f` generates `A` and is
  separable, `f^* : H⁰(A, Ω¹) → Ω¹_{k(X)/k}` is injective. The image consists of
  differentials of the first kind (regular at every divisorial valuation of `k(X)/k`, because
  `f` is defined in codimension 1 on every normal model, L6a), and these form a
  finite-dimensional `k`-space depending only on `k(X)`; its dimension bounds `dim A`. In
  characteristic `p` an extra separability reduction is needed (e.g. Verschiebung on a
  supersingular elliptic curve is purely inseparable and kills the invariant differential),
  which Serre handles by passing to a maximal factor (exposé 10, Th. 1 and Th. 3; see §7A). The
  bound itself, `dim Alb(X) ≤ h⁰(Ω¹)`, holds in every
  characteristic (Igusa, *A fundamental inequality in the theory of Picard varieties*,
  Proc. Nat. Acad. Sci. USA 41 (1955), 317–320; TODO: check the precise reference), so route D
  is not limited to characteristic 0; only the separability step of the proof needs care.
  The detailed plan is below; total ~2900 lines plus the finiteness node D4.
- **Route P (Picard).** `f` generating `A` gives `Â = Pic⁰(A) → Pic(X̄)` with finite kernel
  for a normal projective model `X̄`, so `dim A ≤ dim Pic⁰(X̄)`. Needs D7, the theorem of the
  cube/square, duality — **missing**, well over 15000.
- **Route C (curves).** Bound by the genus of a curve `C ⊆ X` through general points, using
  Jacobians of curves. Needs Jacobians — **missing**, comparable to route P.

Route D is the one closest to what can be built on mathlib; it is still the largest single
step of the project.

*Route D in characteristic 0, for morphisms (the setting of T₀).* Let `k` be algebraically
closed of characteristic 0 and `g : X ⟶ B` generating, `d = dim B`. The argument:
1. `B` has `d` invariant 1-forms `ω₁, …, ω_d ∈ Ω¹(B)`, i.e. `μ^*ω = pr₁^*ω + pr₂^*ω`, whose
   values at the generic point form a `k(B)`-basis of `Ω[k(B)⁄k]`.
2. Pull them back to `X` and look at the generic point: `g^*ωᵢ ∈ Ω[k(X)⁄k]`. The map `g` is not
   dominant, so this needs forms on `B`, not only on `k(B)`: `g^*ω` is the image of `ω` in
   `Ω[𝒪_{B,g(ξ)}⁄k] → Ω[k(X)⁄k]`, `ξ` the generic point of `X`.
3. If `Σ cᵢ g^*ωᵢ = 0`, put `ω = Σ cᵢ ωᵢ`. Invariance gives
   `(sumDiffHom g N)^*ω = Σ (prᵢ^* g^*ω − prᵢ'^* g^*ω)` on `W = (X ⊗ X)ᴺ⁺¹`; the projections
   are dominant, so this vanishes at the generic point of `W`. `sumDiffHom g N` is dominant
   (`Over.IsGenerating.isDominant_sumDiffHom`, **staging**), and in characteristic 0 dominant
   morphisms pull back differentials of function fields injectively (D7 below, **staging**), so
   `ω` vanishes at the generic point of `B`, hence `c = 0`.
4. So `d ≤ dim_k V_X`, where `V_X ⊆ Ω[k(X)⁄k]` is the `k`-span of all `g^*ω`. For a morphism
   `g` defined on all of `X`, `g^*ω` comes from the global form `g^*ω ∈ Ω¹(X)`, so
   `V_X ⊆ image(Ω¹(X) → Ω[k(X)⁄k])`. If `X` is proper, `Ω¹(X)` is finite-dimensional (D4) and
   `N(X) = dim_k Ω¹(X)` works. For non-proper `X` one needs Serre's differentials of the first
   kind on a normal compactification, together with L6a; this is not part of the plan below.

Nodes, with what mathlib has (checked against mathlib master of 2026-12-21) and estimates for
the missing part:
- **D1. Global 1-forms `Ω¹(X) = Γ(X, Ω¹_{X/k})`.** *mathlib:* ring-level `KaehlerDifferential`
  (`Ω[S⁄R]`), `KaehlerDifferential.map`, localization (`KaehlerDifferential.isLocalizedModule`,
  `isLocalizedModule_map` in `RingTheory/Etale/Kaehler.lean`), base change
  (`tensorKaehlerEquiv`, `tensorKaehlerEquivOfFormallyEtale`), finiteness
  (`KaehlerDifferential.finite` for essentially finite type); sheaves of modules on schemes
  (`Scheme.Modules`, `tilde`, `SheafOfModules.IsQuasicoherent`, `IsFiniteType`,
  `IsLocallyFree`); the presheaf construction
  `PresheafOfModules.DifferentialsConstruction.relativeDifferentials'`. **Missing:** the sheaf
  `Ω¹_{X/S}` itself (nothing in `AlgebraicGeometry` uses Kähler differentials). Two designs:
  (a) the quasi-coherent sheaf `Ω_{X/S} : X.Modules`, glued from `tilde Ω[Γ(U)⁄Γ(V)]` or
  sheafified from `relativeDifferentials'`, ~800–1200, with coherence (finite type, from
  `KaehlerDifferential.finite`) another ~150; (b) a light version enough for L8: `Ω¹(X)` as
  compatible families `(ω_U ∈ Ω[Γ(X, U)⁄k])` over the affine opens, ~400. Recommended: (b)
  first, (a) when D4 needs the sheaf. *Staging (stage 11):* the stalk-level layer that both
  designs build on: `Ω[𝒪_{X,x}⁄k]` as `Scheme.Hom.KaehlerStalk` (with its `𝒪_{X,x}`- and
  `k`-module structures and universal derivation `Scheme.Hom.kaehlerStalkD`), the `k`-algebra
  structure `Scheme.Hom.stalkAlgebra` on stalks, and formal smoothness and essential finite type
  of stalks of smooth (resp. locally of finite type) schemes
  (`Scheme.Hom.formallySmooth_stalkAlgebra`, `Scheme.Hom.essFiniteType_stalkAlgebra`), all in
  `AlgebraicGeometry/Kaehler.lean`. The global forms themselves (D1(b)) are still **missing**; the
  natural light definition is the `k`-subspace of `Ω[k(X)⁄k]` of forms lying in the image of
  `Ω[𝒪_{X,x}⁄k]` for every `x`, which for smooth `X` is `Γ(X, Ω¹_{X/k})`. *Staging (stage 12):*
  exactly this definition, `Over.regularForms X` (written `Ω¹_reg(X)` below), in
  `AlgebraicGeometry/Group/InvariantDifferentialPullback.lean`; the restriction
  `Over.toGenericKaehler X x : Ω[𝒪_{X,x}⁄k] → Ω[k(X)⁄k]` is injective for `X` integral and smooth
  (`Scheme.Hom.kaehlerStalkMap_id_injective`: `Ω[𝒪_{X,x}⁄k]` is free, hence torsion-free, and
  `Ω[k(X)⁄k]` is its localization, `KaehlerDifferential.map_injective_of_isFractionRing`), and
  the forms regular at a point are regular on a neighbourhood
  (`Over.exists_mem_range_toGenericKaehler`).
- **D2. Pullback.** `g^* : Ω¹(Y) → Ω¹(X)` for `g` over `k`, functorial, and the map to the generic
  point `Ω¹(X) → Ω[k(X)⁄k]` through `Ω[𝒪_{X,x}⁄k]`, compatible with
  `Scheme.Hom.functionFieldMap` for dominant `g`. *mathlib:* only the ring-level maps.
  **Missing**, ~300 on top of D1(b). *Staging (stage 11):* the stalk-level pullback
  `Scheme.Hom.kaehlerStalkMap : Ω[𝒪_{Y,y}⁄k] → Ω[𝒪_{X,x}⁄k]` for `f : X ⟶ Y` over `k` and a
  specialization `f x ⤳ y` (semilinear over `Scheme.Hom.stalkMapOfSpecializes`, functorial:
  `kaehlerStalkMap_comp`, `kaehlerStalkMap_comp_of_eq`, `kaehlerStalkMap_id_apply`). Taking `x`
  generic and `y = f x` this is exactly the generic pullback `g^*` of step 2 for non-dominant `g`,
  on forms that are regular at `g(ξ)`.
- **D3. Products.** `Ω¹` of `X ⊗ Y` at the generic point is `pr₁^*Ω ⊕ pr₂^*Ω`, so that
  `μ^*ω = pr₁^*ω + pr₂^*ω` makes sense and can be pulled back along `lift`. *mathlib:* only base
  change; `Ω[A ⊗[k] B⁄k] ≅ (A ⊗ B) ⊗_A Ω[A⁄k] ⊕ (A ⊗ B) ⊗_B Ω[B⁄k]` is **missing** (~250);
  scheme level ~150. *Staging (stage 11), at the level of stalks and without the tensor product
  formula:* at every point `z` of a fibre product `X ×_k Y`, the stalk is generated up to
  localization by the two stalks it lies over (`essGenerates_stalkMap_pullback`, via the affine
  cover and `pullbackSpecIso`), hence `Ω[𝒪_z⁄k]` is spanned by pullbacks along the two
  projections (`Scheme.Hom.span_kaehlerStalkMap_eq_top`, and for bases at points inseparable
  from the projections of `z`, `Scheme.Hom.top_le_span_kaehlerStalkMap`). For smooth integral
  factors with integral product, counting ranks (D5 and `topologicalKrullDim_pullback`) turns
  these pullbacks into a basis.
- **D4. Finiteness.** `Γ(X, F)` is finite-dimensional for `F` coherent on `X` proper over `k`;
  only `F = Ω¹_{X/k}` is needed. *mathlib:* only `F = 𝒪_X`
  (`AlgebraicGeometry.finite_appTop_of_universallyClosed`, via the valuative criterion and
  integrality); coherent sheaves, sheaf cohomology of `Scheme.Modules` and Chow's lemma are
  absent. For `H⁰` only left exactness is used, so a dévissage needs no higher cohomology, but its
  base case (rank-one torsion-free sheaves on integral proper schemes) is a Riemann–Roch-type
  finiteness that is not available either; the standard proofs go through Čech cohomology of
  `𝒪(n)` on `ℙⁿ` and Chow's lemma. **Missing**, ~2500–4000; the largest node of route D, and
  of independent interest.
  *Projective route (chosen, stage 13).* For `X` projective only `Ω¹_reg(X)` is needed, and
  there is a route that uses neither coherent sheaves nor cohomology, nor normality of `X`. Let
  `X ⊆ ℙⁿ` be integral of dimension `d` over an infinite field `k` of characteristic 0 (or with
  `k(X)` separable over a purely transcendental subfield). Choose linear forms `y₀, …, y_d` with
  `X ∩ V(y₀, …, y_d) = ∅` (graded Noether normalization), so that the projection `X → ℙ^d` is
  finite. Put `uᵢ = yᵢ / y₀`, `F = k(u) ⊆ K = k(X)`, `P₀ = k[u]` and, for a second index `i₀`,
  `P₁ = k[w]` with `w = chartCoord u i₀` (`w_{i₀} = 1 / u_{i₀}`, `wᵢ = uᵢ / u_{i₀}`), the
  coordinate rings of the charts `y₀ ≠ 0` and `y_{i₀} ≠ 0` of `ℙ^d`. The rings of sections of
  `U_j = X ∩ D₊(y_j)` (`j = 0, i₀`) are integral over `P_j`. Two charts suffice: their complement
  in `ℙ^d` has codimension 2. The nodes:
  - **D4a. Regular forms on affine opens.** For `X` integral and `U` a nonempty affine open,
    `ω ∈ Ω[k(X)⁄k]` is regular at every point of `U` iff it lies in the image of `Ω[Γ(U)⁄k]`:
    the ideal of `r ∈ Γ(U)` with `r ω` in that image lies in no prime, because `Ω[𝒪_{X,x}⁄k]`
    is the localization of `Ω[Γ(U)⁄k]`. — **staging** (stage 13):
    `Scheme.Hom.exists_sectionsKaehlerMap_eq`, `Over.mem_range_sectionsToGenericKaehler_iff`,
    `Over.mem_regularForms_iff` (regular forms are the forms coming from every nonempty affine
    open), in `AlgebraicGeometry/Kaehler.lean` and `Group/InvariantDifferentialPullback.lean`.
  - **D4b. Common denominators for derivatives.** For `R` integrally closed with fraction field
    `F`, `L / F` finite separable and a derivation `∂` with `∂(R)` integral over `R`, there is
    `D ∈ R ∖ 0` with `D ∂b` integral over `R` for all `b` integral over `R` (discriminant of a
    primitive element `θ`, `discr · b ∈ R[θ]`, and a denominator of `1 / f'(θ)`). — **staging**:
    `Derivation.exists_mul_isIntegral` in `RingTheory/Kaehler/ProjectiveCharts.lean`.
  - **D4c. Finiteness through the trace.** With `R, R'` both of fraction field `F`, `c ∈ F` and
    every element of `R'` of the form `r cᴰ`, if the spaces `{t ∈ F : t integral over R,
    t cᴺ integral over R'}` (sections of `𝒪(N)` over the two charts) are finite-dimensional, so
    are the corresponding spaces in `L`, by `h ↦ (Tr(h θⁱ))ᵢ` for a suitable primitive `θ`. —
    **staging**: `twoChartSubmodule`, `finiteDimensional_twoChartSubmodule`.
  - **D4d. Sections of `𝒪(N)` on `ℙ^d`.** In `F = k(u)` these are polynomials of total degree
    `≤ N` (`P₀`, `P₁` are polynomial rings, hence integrally closed; homogenization of elements
    of `k[w]`). — **staging**: `exists_aeval_chartCoord_mul_pow_eq`,
    `aeval_mul_inv_pow_mem_adjoin_chartCoord`, `algebraicIndependent_chartCoord`,
    `AlgebraicIndependent.totalDegree_le_of_mul_inv_pow_mem`.
  - **D4e. Algebraic finiteness.** For `k`-subalgebras `B₀, B₁ ⊆ K` integral over `P₀`, `P₁`, the
    forms coming from both `Ω[B₀⁄k]` and `Ω[B₁⁄k]` form a finite-dimensional space: in the
    basis `d uᵢ` of `Ω[K⁄k]` (`AlgebraicIndependent.exists_basis_kaehlerDifferential`), the
    coordinates of such forms, times fixed nonzero elements (D4b for `∂/∂uᵢ`, which preserves
    `P₀` and `P₁`), are sections of `𝒪(N)` over the two charts (D4c, D4d). — **staging**:
    `finiteDimensional_range_map_inf_range_map`.
  - **D4f. Finiteness from two charts.** If an integral `X` over `k` has nonempty affine opens
    `U₀`, `U₁` and algebraically independent `u ∈ k(X)` with `k(X) / k(u)` finite separable,
    `Γ(U₀)` integral over `k[u]` and `Γ(U₁)` integral over `k[chartCoord u i₀]`, then
    `Ω¹_reg(X)` is finite-dimensional (D4a + D4e). — **staging**:
    `Over.finiteDimensional_regularForms_of_charts`; with stage 12, such `X` (geometrically
    integral of finite type, `k` algebraically closed of characteristic 0) has an Albanese
    morphism: `Over.exists_isAlbaneseHom_of_charts`.
  - **D4g. Projective schemes and their charts.** Mathlib has neither `ℙⁿ_k` nor a predicate
    for projective schemes. Convention: `X` is projective over `k` if `X ≅ Proj S` over `k`
    (`Proj.over`, structure morphism `Proj.toSpec = toSpecZero ≫ Spec k → Spec S₀`) for a graded
    `k`-algebra `S` that is a domain of finite type, generated in degree `1`. Charts: the ring
    `S_(f)` of sections of `D₊(f)` maps to `k(X)` by `Proj.awayToFunctionField` (injective;
    compatible with `awayMap`). It is `k`-linear (`Proj.awayToFunctionField_algebraMap`, via
    `Proj.toSpecZero_appTop_map`: on `D₊(f)` the structure map is `S₀ → S_(f)` on sections).
    `D₊(f)` is nonempty for `f ≠ 0` in a domain (`Proj.nonempty_basicOpen`), and `k(X)` is the
    fraction field of `Γ(D₊(f))` (mathlib's `functionField_isFractionRing_of_isAffineOpen`). The
    `k`-algebra structure on homogeneous localizations is
    `HomogeneousLocalization.algebraOfGradeZero`. — **staging** (stage 14), in
    `AlgebraicGeometry/ProjectiveSpectrum/{Basic,RegularForms}.lean`.
  - **D4h. Graded Noether normalization.** For such `S` and `k` infinite, there are
    algebraically independent `y₀, …, y_d ∈ S₁` with `S` integral over `k[y]`. By induction on
    the number of degree-`1` generators: a nonzero homogeneous relation `F` with `F(a) ≠ 0`,
    `a_j = 1`, makes `x_j` integral over `k[xᵢ - aᵢ x_j]`, since `F(x - a x_j + a T)` has
    leading coefficient `F(a)`. — **staging**:
    `GradedAlgebra.exists_algebraicIndependent_isIntegral`
    (`RingTheory/GradedAlgebra/NoetherNormalization.lean`), with
    `MvPolynomial.decompose_aeval` (homogeneous components of `P(y)`) and
    `GradedAlgebra.exists_aeval_isHomogeneous_eq_zero` (homogeneous integral equations).
  - **D4i. Charts of the projection.** For `f` of degree `1`: `S_(f)` is integral over
    `k[y / f]` (homogeneous integral equation divided by a power of `f`), generated by `x / f`
    for degree-`1` generators `x` of `S`, and the `y_{i+1} / y₀` are algebraically
    independent in `S_(y₀)` (homogenize a relation). In `k(X)`, `yⱼ / y₁ = (yⱼ / y₀)(y₁ / y₀)⁻¹`,
    so `S_(y₁)` is integral over `k[chartCoord u 0]`, `uᵢ = y_{i+1} / y₀`; `k(X)` is finite over
    `k(u)`. — **staging**: `HomogeneousLocalization.Away.isIntegral_of_isIntegral`,
    `Away.adjoin_mk_eq_top`, `Away.algebraicIndependent_mk`, `Away.mk_aeval`
    (mirror `RingTheory/GradedAlgebra/HomogeneousLocalization.lean`),
    `Proj.awayToFunctionField_mk_mul_mk`, `Proj.finiteDimensional_of_isIntegral`.
  - **D4j. Assembly.** — **staging**: `Proj.finiteDimensional_regularForms`
    (`FiniteDimensional k (Over.regularForms (Proj.over 𝒜))` in characteristic 0, for `Proj S`
    integral; if `d = 0` then `k(X)` is finite separable over `k` and `Ω[k(X)⁄k] = 0`),
    `Over.finiteDimensional_regularForms_of_iso` (invariance under isomorphisms over `k`) and
    `Over.exists_isAlbaneseHom_of_iso_proj`: over `k` algebraically closed of characteristic 0,
    every geometrically integral `X` of finite type with `X ≅ Proj S` as above has an Albanese
    morphism. Smoothness and a `k`-point are not needed (`k` is algebraically closed).
  The projective route of D4 is complete (~1150 lines in stage 13, ~1000 in stage 14); no
  sheaf theory was used. Alternatives considered: the graded-module argument for `Γ(X, Ω¹)` needs
  Serre's comparison of graded modules with sheaves on `Proj` (which uses cohomology of
  `𝒪(n)`); a Hartogs-type argument via the normalization of the homogeneous coordinate ring
  needs graded integral closures and "normal noetherian domains are intersections of their
  localizations at height-one primes", both missing from mathlib. The route above needs only
  integrality, traces and discriminants, which mathlib has.

- **D5. Smooth group schemes: the cotangent space.** For `G` smooth over `k`, `e^*Ω_{G/k}` has
  dimension `dim G`. *mathlib:* `smooth_of_grpObj`, `SmoothOfRelativeDimension`,
  `IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential`,
  `Smooth.exists_span_eq_top_isStandardSmooth`; *staging (stage 10):* the generic version
  `dim_{k(X)} Ω[k(X)⁄k] = dim X` (`Scheme.Hom.finrank_kaehlerDifferential_functionField`).
  *Staging (stage 11):* at every point. For `X` integral and smooth over a perfect field,
  `Ω[𝒪_{X,x}⁄k]` is free of rank `dim X` for every `x`
  (`Scheme.Hom.free_kaehlerDifferential_stalk`, `Scheme.Hom.finrank_kaehlerDifferential_stalk`:
  the stalk is formally smooth and essentially of finite type, so `Ω` is finite projective over a
  local ring, hence free, and its rank is read off at the generic point), so its fibre
  `κ(x) ⊗ Ω[𝒪_{X,x}⁄k]` has dimension `dim X`
  (`Scheme.Hom.finrank_residueField_tensor_kaehlerDifferential_stalk`); at a `k`-point this is
  the cotangent space `e^*Ω_{G/k}`.
- **D6. Invariant differentials.** For a commutative smooth group scheme `G` over `k`, the
  invariant forms (`μ^*ω = pr₁^*ω + pr₂^*ω`) form a `k`-space of dimension `dim G` whose generic
  values are a `k(G)`-basis of `Ω[k(G)⁄k]`; via the shear isomorphism `(x, y) ↦ (x, xy)`,
  `Ω_{G/k} ≅ 𝒪_G ⊗ e^*Ω_{G/k}`. *mathlib:* nothing (Lie theory exists only for manifolds).
  *Staging (stage 11), for an abelian variety `G` over an algebraically closed field, with
  translation invariance by `k`-points* (new file
  `AlgebraicGeometry/Group/InvariantDifferential.lean`):
  the differentials `ω ∈ Ω[k(G)⁄k]` with `τ_g^*ω = ω` for every translation `τ_g : x ↦ x * g`
  (`InvariantDifferential.invariant`) form a `k`-space of dimension `dim G`
  (`InvariantDifferential.finrank_invariant`) containing a `k(G)`-basis of `Ω[k(G)⁄k]`
  (`InvariantDifferential.exists_basis_mem_invariant`). The proof avoids the sheaf `Ω_{G/k}` and
  works with stalks only. At `z₀ = (1, ξ)` (`ξ` the generic point), pullbacks of bases along the
  two projections form a basis of `Ω[𝒪_{G×G,z₀}⁄k]` (D3 and D5 above). The coordinates of
  `μ^*ω` along the first factor, reduced along `x ↦ (1, x)`, give a `k(G)`-linear map
  `θ : Ω[k(G)⁄k] → k(G)ⁿ`, "`ω` translated to the origin". It is bijective because the shear
  isomorphism `(x, y) ↦ (x * y, y)` maps `(ξ, ξ)` to `z₀` and turns the pullbacks along the two
  projections at `(ξ, ξ)` into `μ^*` and `pr₂^*`. It intertwines `τ_g^*` with `τ_g` acting on
  coordinates, because `μ ∘ (1 × τ_g) = τ_g ∘ μ`. Rational functions invariant under all
  translations are constant: they are regular on a translation-stable open, which contains every
  closed point, hence is everything, and `Γ(G, 𝒪) = k`. So the invariant differentials are
  `θ⁻¹(kⁿ)`. *Staging (stage 12),* in `AlgebraicGeometry/Group/InvariantDifferentialPullback.lean`:
  (a) invariant differentials are regular at every point
  (`InvariantDifferential.regularLocus_eq_univ`): the regular locus is open, contains the generic
  point and is translation-stable, and translations act transitively on closed points
  (`InvariantDifferential.exists_translation_apply_eq`). By injectivity of
  `Ω[𝒪_{G,x}⁄k] → Ω[k(G)⁄k]` the value `InvariantDifferential.valueAt x ω ∈ Ω[𝒪_{G,x}⁄k]` is
  unique, so `ω` pulls back along any `φ : A ⟶ G` at any point `a` of `A`
  (`InvariantDifferential.pullbackAt φ a ω`, the pullback of `valueAt (φ a) ω`; functorial, and
  compatible with specializations and with restriction to the generic point). (b) Additivity at
  every point: `(φ * ψ)^*ω = φ^*ω + ψ^*ω` and `(φ⁻¹)^*ω = −φ^*ω` for all `φ ψ : A ⟶ G`
  (`InvariantDifferential.pullbackAt_mul`, `pullbackAt_inv`). The proof avoids "a basis at every
  point": `η = μ^*ω − pr₁^*ω − pr₂^*ω` is an invariant differential of the abelian variety `G × G`,
  so its coordinates in the basis `pr₁^*bᵢ, pr₂^*bᵢ` of `Ω[k(G × G)⁄k]` (`bᵢ` an invariant basis)
  are translation-invariant, hence constants `aᵢ, cᵢ ∈ k`
  (`InvariantDifferential.exists_algebraMap_eq_of_forall_translationFun_eq` for `G × G`). So
  `η = pr₁^*ω₁ + pr₂^*ω₂` with `ω₁, ω₂` invariant, at the generic point and then, by injectivity,
  at every point of `G × G`. Pulling back along `lift 1 (𝟙 G)` and `lift (𝟙 G) 1` (where `μ`
  becomes the identity and the pullback along the constant projection is zero, since
  `Ω[k⁄k] = 0`) gives `ω₂ = 0` and `ω₁ = 0`.
- **D7. Pullback along dominant morphisms in characteristic 0.** For a dominant `f : X ⟶ Y` of
  integral schemes locally of finite type over `k`, `Ω[k(Y)⁄k] → Ω[k(X)⁄k]` is injective. —
  **staging** (stage 10): `Scheme.Hom.functionField_kaehlerMap_injective` (new file
  `AlgebraicGeometry/Kaehler.lean`), from `KaehlerDifferential.map_injective_of_formallySmooth`
  and `KaehlerDifferential.mapBaseChange_injective_of_formallySmooth` (mirror
  `RingTheory/Kaehler/JacobiZariski.lean`; the Jacobi–Zariski sequence
  `H₁(L_{T/S}) → T ⊗ Ω[S⁄R] → Ω[T⁄R]`, mathlib's `Algebra.H1Cotangent.exact_δ_mapBaseChange`)
  and mathlib's `Algebra.FormallySmooth.of_perfectField`. Also staging: `Ω[L⁄k]` has a basis
  indexed by a separating transcendence basis
  (`AlgebraicIndependent.nonempty_basis_kaehlerDifferential`), so
  `dim_L Ω[L⁄k] = trdeg_k L` over a perfect field (`KaehlerDifferential.finrank_eq_trdeg`, mirror
  `RingTheory/Smooth/Field.lean`). In characteristic `p` this is where separability enters.
- **D8. Assembly.** Steps 1–4 above: `dim B ≤ dim_k V_X`, and for `X` proper
  `dim B ≤ dim_k Ω¹(X)`; then `Over.exists_isAlbaneseHom_of_forall_topologicalKrullDim_le`.
  *Staging (stage 12)* up to the finiteness of `Ω¹_reg(X)`, in
  `AlgebraicGeometry/Group/GeneratedDifferential.lean`: steps 1–3 for morphisms
  (`InvariantDifferential.injective_pullbackAt_of_isGenerating`,
  `InvariantDifferential.finrank_pullbackSpan_of_isGenerating`), the inclusion
  `V(g) ⊆ Ω¹_reg(X)` (`InvariantDifferential.pullbackSpan_le_regularForms`), and
  `Over.exists_isAlbaneseHom_of_finiteDimensional_regularForms`.

*Smallest meaningful sub-targets.* (i) D5 + D6 alone: "the invariant 1-forms of a smooth
commutative group scheme over `k` form a space of dimension `dim G`", a classical theorem in its
own right. **Staging (stage 11)** for abelian varieties over an algebraically closed field (any
characteristic), as rational differentials invariant under translations by `k`-points; see D6.
(ii) L8 without D4, in the sharper form with `V_X`. The hypothesis "`Ω¹(X)` finite-dimensional"
of the first version of this plan only holds for proper `X` (already `Ω¹(𝔸¹) = k[x] dx`), so
the statement is phrased with the span of pulled-back invariant forms instead. Precisely: let
`k` be algebraically closed of characteristic 0, `X` an integral scheme locally of finite type
over `k`, and for a morphism `g : X ⟶ B` over `k` to an abelian variety let
`V(g) ⊆ Ω[k(X)⁄k]` be the `k`-span of the `g^*ω` (D2: pullback through `Ω[𝒪_{B,g(ξ)}⁄k]`,
which needs D6 (a)), `ω` invariant. Then

> if `g` generates `B`, `dim B ≤ dim_k V(g)`;

and with `V_X` the sum of the `V(g)` over all `g`, `dim B ≤ dim_k V_X` for all generating `g`.
Proof: steps 1–3 above, with step 1 from D6 (`exists_basis_mem_invariant` and (b)), step 3
from D7 (`Scheme.Hom.functionField_kaehlerMap_injective`) along the dominant
`sumDiffHom g N` (`Over.IsGenerating.isDominant_sumDiffHom`). No finiteness of `Ω¹(X)` is
used, so D4 is not needed. **Staging (stage 12)**, for `X` geometrically integral of finite
type over `k` (algebraically closed of characteristic 0), with
`V(g) = InvariantDifferential.pullbackSpan g`: `g^*` is injective on invariant differentials
(`InvariantDifferential.injective_pullbackAt_of_isGenerating`), so
`dim_k V(g) = dim B` (`InvariantDifferential.finrank_pullbackSpan_of_isGenerating`,
`InvariantDifferential.topologicalKrullDim_le_finrank_pullbackSpan`). The vanishing of
`s^*ω` for `s = sumDiffHom g n` uses additivity (D6 (b)) at the generic point of
`(X × X)ⁿ⁺¹` and that projections of products with a `k`-point map generic points to generic
points (`Over.fst_genericPoint`, `Over.snd_genericPoint`); no smoothness of `X` is needed. (iii)
*(ii) plus D4 gives L8 for proper `X`.* For `X` proper,
each `g^*ω` is the generic value of the global form `g^*ω ∈ Ω¹(X)`, so `V_X` lies in the image
of `Ω¹(X) → Ω[k(X)⁄k]`, which is finite-dimensional by D4. Hence `dim B ≤ dim_k Ω¹(X)` for every
generating `g`, which is L8 for morphisms. `Over.exists_isAlbaneseHom_iff` (**staging**) then
gives T for morphisms out of proper varieties in characteristic 0. For non-proper `X`, one needs
the finiteness of `V_X` itself, via differentials of the first kind on a normal compactification
together with L6a (step 4).

*What remains for L8 (after stage 12).* Since `V(g) ⊆ Ω¹_reg(X)` for every `g` and
`Over.exists_isAlbaneseHom_of_finiteDimensional_regularForms` is staging, L8 for morphisms out of
`X` (characteristic 0) reduces to the single statement

> `FiniteDimensional k (Over.regularForms X)`.

- *Proper `X`.* For `X` smooth and proper, `Ω¹_reg(X) = Γ(X, Ω¹_{X/k})`; its finiteness is D4 for
  `F = Ω¹_{X/k}`. A direct route avoiding the sheaf: choose a finite affine cover `Uᵢ = Spec Aᵢ`
  of `X`; `Ω¹_reg(X)` embeds into `∏ Ω[Aᵢ⁄k]` (forms regular on `Uᵢ` come from `Ω[Aᵢ⁄k]`, the
  stalk-to-ring step of D1(b), **staging** as D4a for any integral `X`), and one still needs that
  the compatible
  families form a finite-dimensional space, which is the actual content of D4 (it fails for
  affine `X`). The staged statement does not assume `X` smooth: for any integral `X`,
  `Ω¹_reg(X) = Γ(X, F)` for the coherent sheaf `F`, the image of `Ω¹_{X/k}` in the constant sheaf
  `Ω[k(X)⁄k]`, so for proper `X` its finiteness is again D4.
- *Projective `X` (stage 13).* Two affine charts suffice (D4, projective route): the algebraic
  core and the reduction to two charts with integrality data are **staging**
  (`finiteDimensional_range_map_inf_range_map`, `Over.finiteDimensional_regularForms_of_charts`).
  The chart data for `X ≅ Proj S` (D4g–D4j) is **staging** (stage 14), so `Ω¹_reg(X)` is
  finite-dimensional and `X` has an Albanese morphism (`Over.exists_isAlbaneseHom_of_iso_proj`).
- *Non-proper `X`.* `Ω¹_reg(X)` is infinite-dimensional in general (`Ω¹(𝔸¹) = k[x] dx`), so one
  needs a smaller `g`-independent space containing all `V(g)`: Serre's differentials of the first
  kind (regular at every divisorial valuation of `k(X)/k`). That `g^*ω` is of the first kind
  needs that `g` extends to codimension-one points of a normal compactification (L6a), and their
  finiteness is again D4 on that compactification.

**L9. Products of universal candidates.** Given generating `fᵢ : X ⤏ Aᵢ` (`i = 1, 2`), the map
`(f₁, f₂) : X ⤏ A₁ × A₂` generates an abelian subvariety `B` projecting onto both. —
E10 §3 (check) — L2', L7c — **staging** (stage 9), over any field, for morphisms
`gᵢ : X ⟶ Aᵢ`, in `AlgebraicGeometry/Group/Generated.lean`:
- functoriality of generated subvarieties: for a homomorphism `φ : B ⟶ B'`, the subvariety
  generated by `g ≫ φ` is the image under `φ` of the one generated by `g`
  (`Over.range_generatedι_comp_hom`; `Over.sumDiffHom_comp`; `⊆` by minimality, `⊇` because `φ`
  maps the closure of the image of `sumDiffHom g N` into the closure of the image of
  `sumDiffHom (g ≫ φ) N`); in particular, if `g ≫ φ` generates `B'` then `φ` is surjective
  (`Over.IsGenerating.surjective_of_comp`);
- applied to the projections `A₁ × A₂ ⟶ Aᵢ`, the subvariety generated by `lift g₁ g₂` maps onto
  `A₁` if `g₁` generates `A₁` (`Over.IsGenerating.surjective_generatedι_lift_fst`, `_snd`);
- for a `k`-point `x₀` of `X`, `x ↦ g x − g x₀` is a morphism `Over.toGenerated g x₀` into the
  subvariety generated by `g`, and it generates it (`Over.isGenerating_toGenerated`).

**L10. Stabilisation.** Choose a generating `(A, α)` with `dim A` maximal (L8). For any other
generating `(A', f')`, the subvariety `B ⊆ A × A'` of L9 has `B → A` an isogeny; bounding the
degree of these isogenies (Serre: by a second maximality argument on the degree, using the
finiteness of kernels) and taking a maximal one gives `B ≅ A`, i.e. `f'` factors through `α`.
A concrete way to bound the degree: factor `Xⁿ ⤏ B → A` with `Xⁿ ⤏ A` dominant (L7c). Then
`k(B)` lies in the algebraic closure of `k(A)` inside `k(Xⁿ)`, which is a finite extension of
`k(A)` because `k(Xⁿ)` is finitely generated; its degree bounds `[k(B) : k(A)]` independently of
`B`. To be compared with Serre's text. —
E10 §3 (check) — L8, L9, isogenies (finite surjective homomorphisms, degree, kernel) —
**staging** (stage 10), conditional only on L8. The degree bound is the function-field argument
above, and it needs no separability, so it holds in every characteristic:
- *field theory* (mirror `FieldTheory/FinTrdeg.lean`): in a finitely generated extension `M / F`,
  the algebraic subextensions `L` have `[L : F] ≤ [M : F(y)]` for a transcendence basis `y`
  (`Algebra.EssFiniteType.exists_finrank_le`; any `L` with `[L : F]` finite is algebraic, and
  infinite extensions have `finrank` zero), because `F`-linearly independent elements of `L` stay
  linearly independent over `F(y)` (`AlgebraicIndependent.linearIndependent_adjoin`; this is the
  linear disjointness of `L` and `F(y)`, stated as such in
  `AlgebraicIndependent.linearDisjoint_adjoin`, proved by clearing denominators in `F[y]` and using
  that `y` stays algebraically independent over `L`, mathlib's
  `AlgebraicIndependent.extendScalars`);
- *schemes* (`AlgebraicGeometry/Degree.lean`): for a dominant `f : X ⟶ Y` of integral schemes
  over `k` with `X` locally of finite type, the degrees of the dominant `h : Z ⟶ Y` through
  which `f` factors by a dominant `X ⟶ Z` are bounded (`Scheme.Hom.exists_degree_le`);
- *abelian varieties* (`AlgClosed/Albanese.lean`): if the generated abelian varieties have
  dimension `≤ N`, then for generating `γ : X ⟶ C` and `q : C ⟶ A` with `γ ≫ q = α`, the
  morphism `sumDiffHom γ N` is dominant (`Over.IsGenerating.isDominant_sumDiffHom_of_le`, since
  `generatedIndex γ ≤ dim C ≤ N`) and `sumDiffHom γ N ≫ q = sumDiffHom α N`, so `deg q` is
  bounded in terms of `α` alone (`Over.exists_degree_le_of_forall_topologicalKrullDim_le`).
The second hypothesis of T₀ is therefore redundant. Characteristic `p` needs care in L10 only
for the comparison with Serre's argument, not for the bound.

*Isogeny facts needed by L10 (and T₀).* Working through the argument below, the kernel of an
isogeny is never used; only the degree is. With `deg f = [k(X) : k(Y)]` for a dominant morphism
`f : X ⟶ Y` of integral schemes (`Module.finrank`, so `0` for an infinite extension), the facts
used are:
- **I1.** Function fields are functorial for dominant morphisms (`f` maps the generic point to
  the generic point), compatibly with composition and with the `k`-algebra structures. —
  **staging**, mirror `AlgebraicGeometry/FunctionField.lean`:
  `Scheme.Hom.genericPoint_eq_of_isDominant`, `Scheme.Hom.functionFieldMap`,
  `Scheme.Hom.functionFieldMap_id`, `Scheme.Hom.functionFieldMap_comp`,
  `Scheme.Hom.germToFunctionField_functionFieldMap`.
- **I2.** Multiplicativity: `deg (f ≫ g) = deg f · deg g` (tower law), and `deg (𝟙 X) = 1`. —
  **staging**, new file `AlgebraicGeometry/Degree.lean`: `Scheme.Hom.degree`,
  `Scheme.Hom.degree_comp`, `Scheme.Hom.degree_id`, and `Scheme.Hom.degree_eq_one_iff` (degree
  one means the function field map is bijective).
- **I3.** Finiteness: a dominant morphism of integral schemes of finite type over `k` with
  `dim X ≤ dim Y` has `0 < deg f` (`k(X)/k(Y)` has transcendence degree `0`, so it is algebraic,
  and it is essentially of finite type, so it is finite). — **staging**:
  `Scheme.Hom.degree_pos`.
- **I4.** Degree one: over an algebraically closed field, a surjective homomorphism of abelian
  varieties of degree `1` is an isomorphism. Proof: an isomorphism of function fields spreads
  out to an inverse over a nonempty open `V ⊆ A`; the translates of `V` by `q(c)`, `c ∈ C(k)`,
  cover all closed points of `A` (since `q` is surjective on `k`-points), hence cover `A`
  (Jacobson), and `q` is an isomorphism over each of them because `q` commutes with the
  translations. Being an isomorphism is local on the target. — **staging**:
  `IsAbelianVariety.isIso_of_degree_eq_one` (new file `AlgebraicGeometry/AlgClosed/Isogeny.lean`);
  the spreading out is `Scheme.Hom.exists_isIso_morphismRestrict_of_bijective` (mirror
  `AlgebraicGeometry/SpreadingOut.lean`, for dominant morphisms of integral separated schemes
  locally of finite type over a base), surjectivity on `k`-points is
  `Over.exists_comp_eq_of_surjective` (mirror `AlgebraicGeometry/AlgClosed/Basic.lean`), and the
  translations are `translationIso_hom_comp`, `comp_translationIso_hom`.
"Isogeny" itself (surjective homomorphism of abelian varieties of the same dimension) does not
need to be a separate definition for T₀, and neither does the kernel.

The bounded-case argument (T₀), for morphisms `X ⟶ A` over an algebraically closed field and with
a base point `x₀ ∈ X(k)` (it exists since `X` is nonempty of finite type):
1. Among the generating morphisms `α : X ⟶ A` with `α(x₀) = 0` choose one with `dim A` maximal
   (bounded by hypothesis; the trivial abelian variety gives one generating morphism).
2. Fix such `(A₀, α₀)`. Among generating `α : X ⟶ A` with `α(x₀) = 0` and homomorphisms
   `p : A ⟶ A₀` with `α ≫ p = α₀`, choose one with `deg p` maximal (bounded by hypothesis;
   `(A₀, α₀, 𝟙)` has degree `1`, so the maximum is at least `1`).
3. Given `g : X ⟶ B` with `g(x₀) = 0`, let `C` be generated by `lift α g` (L9) and `γ : X ⟶ C` the
   induced map, which generates `C`; `q : C ⟶ A` the projection, so `γ ≫ q = α`. By L9 `q` and
   `p` are surjective, so `dim A₀ ≤ dim A ≤ dim C ≤ dim A₀` (the last by step 1), and
   `0 < deg q` (I3). By step 2, `deg q · deg p = deg (q ≫ p) ≤ deg p` (I2), so `deg q = 1` and
   `q` is an isomorphism (I4). Then `h = q⁻¹ ≫ (C ⟶ B)` is a homomorphism with `α ≫ h = g`.
4. For arbitrary `g`, apply 3 to `g - g(x₀)` and add the constant `g(x₀)`; uniqueness of the
   translated homomorphism `h` holds because `α` generates `A` (L7c): a homomorphism that is
   constant on `α(X)` kills `sumDiffHom α N`, whose image is dense in `A`.

**L11. Existence (T).** Combine L0, L6 (reduce to morphisms from the smooth locus), L5
(factorisations are translated homomorphisms), L10 (existence of the factorisation) and
L7c/L5 (uniqueness: two translated homomorphisms agreeing on a generating `α(X)` are equal). —
E10 §3 (check) — **missing** as stated (needs L6 and L8). The formal part is **staging** (stage 9)
as the bounded-case theorem T₀ for morphisms: `Over.exists_isAlbaneseHom` (new file
`AlgebraicGeometry/AlgClosed/Albanese.lean`), following the argument above, with uniqueness
`Over.IsGenerating.hom_ext` (`Generated.lean`; it does not need L5) and existence of a base point
`Over.nonempty_point`. Since stage 10 it needs only the bound on dimensions
(`Over.exists_isAlbaneseHom_of_forall_topologicalKrullDim_le`), and that bound is necessary
(`Over.exists_isAlbaneseHom_iff`).

**L12. Uniqueness of the Albanese map.** Two Albanese maps `α : X ⤏ A`, `α' : X ⤏ A'` differ by
a unique isomorphism `A ≅ A'` which is a translated homomorphism. — E10 §1, generalities on
universal morphisms (check) — needs only: identities and compositions of translated
homomorphisms are translated homomorphisms, and `RationalMap.compHom` is compatible with
composition (mathlib: `Scheme.RationalMap.compHom`, `Scheme.Hom.toPartialMap_compHom` and related
lemmas) — **staging**: `IsAlbaneseMap.iso` (the isomorphism), `IsAlbaneseMap.existsUnique_iso`
(its uniqueness), `IsAlbaneseMap.isTranslatedHom_iso_hom`/`_inv`, `IsAlbaneseMap.compHom_iso_hom`,
and conversely `IsAlbaneseMap.of_iso` (composing with an isomorphism that is a translated
homomorphism in both directions gives an Albanese map). Supporting API: `IsAlbaneseMap.desc`
(the factorisation), `IsAlbaneseMap.eq_desc`, `IsAlbaneseMap.hom_ext`, and
`Scheme.RationalMap.compHom_id`, `Scheme.RationalMap.compHom_compHom` (**staging**). Purely
formal: **no geometric input**.

**L13. Pointed version.** With a base point `x₀ ∈ dom α`, normalising `α(x₀) = 0`, the
factorisations become homomorphisms. — E10 §1 (check) — L5, L12 — **staging**:
`AlgebraicGeometry.IsAlbaneseMap.isMonHom_desc` and `IsAlbaneseMap.existsUnique_isMonHom` (if
`α(x₀) = 0` then every `g : X ⤏ B` with `x₀ ∈ dom g` and `g(x₀) = 0` is `h ∘ α` for a unique
homomorphism `h`), and `IsAlbaneseMap.translate` (composing `α` with the translation by
`α(x₀)⁻¹` gives an Albanese map with `α(x₀) = 0`). Values of rational maps at points of the
domain: `Scheme.RationalMap.eval` with `Scheme.RationalMap.eval_compHom`,
`Scheme.PartialMap.eval_toRationalMap`, `Scheme.Hom.eval_toRationalMap` (**staging**; `X`
reduced and `Y` separated). Not done: the converse, that `α(x₀) = 0` together with the pointed
property makes `α` an Albanese map. It needs `x₀ ∈ dom g` for every `g : X ⤏ B`, which holds
when `X` is smooth by Weil's extension theorem (L6) but not in general.

**L14. Functoriality, Albanese of an abelian variety.** `Alb(A) = A` with `α = id`;
`X ↦ Alb(X)` is functorial for dominant rational maps. — E10 §3/§4 (check) — L5, L6, L12 —
**missing**, ~400. The statement for *morphisms* `A ⟶ B` in place of rational maps only needs
L5, not L6, and is T₁ below (**staging**).

**L15 (E10 §4, E11; not needed for T).** Duality `Alb(X) = Pic⁰(X̄)^∨` for normal projective
`X̄` (E10, check), generalized Albanese for commutative algebraic groups and differentials of
the third kind (E11). Out of scope for this project's first milestone.

---

## 4. Size and route

Rough total for T along route D: **15 000 – 25 000 lines** of new Lean on top of current
mathlib; along route P considerably more. The largest missing foundations, in order of size:

1. Kähler differentials on schemes, invariant differentials on group schemes and finiteness of
   `H⁰` of coherent sheaves on proper schemes (route D, nodes D1–D8 under L8, ~2900 plus
   ~2500–4000 for D4) — or the Picard scheme and duality (route P).
2. Weil's extension theorem, including "regular local rings are UFDs" (possibly avoidable for
   T, see the open question under L6).
3. Dimension theory of varieties and abelian subvarieties: **staging** (L7c, L7d, L7e) except
   for the dimension of fibres.
4. Isogenies and their degrees: the facts used by T₀ (I1–I4 under L10) and the bound on the
   degrees are **staging**.
5. Rigidity and its corollaries (comparatively small, mostly on top of existing mathlib).

**Shorter, formalisable intermediate targets** (each meaningful on its own):

- **T₀ (morphisms, smooth projective `X`, bounded case).** "If the abelian varieties generated
  by morphisms `X ⟶ A` have bounded dimension and the relevant isogeny degrees are bounded,
  then an Albanese map exists": isolates the formal and group-theoretic part (L9, L10, L11)
  from L8. Avoids both L6 and L8. **staging**: `AlgebraicGeometry.Over.exists_isAlbaneseHom`,
  over an algebraically closed field, for `X` geometrically integral of finite type (no
  smoothness or properness needed), with the hypotheses: (a) every `B` generated by a morphism
  `X ⟶ B` has `dim B ≤ n`; (b) for every generating `α : X ⟶ A` there is `d` with `deg q ≤ d`
  for all homomorphisms `q : C ⟶ A` with `γ ≫ q = α`, `γ : X ⟶ C` generating. The conclusion is
  `IsAlbaneseHom α` for some `α : X ⟶ A`. **T₀ is sharp** (stage 10, **staging**): (a) implies
  (b) (`Over.exists_degree_le_of_forall_topologicalKrullDim_le`, see L10), so
  `Over.exists_isAlbaneseHom_of_forall_topologicalKrullDim_le` needs only (a); and (a) holds
  whenever an Albanese morphism `a : X ⟶ Alb` exists (`IsAlbaneseHom.topologicalKrullDim_le`:
  a generating `g` factors as `a ≫ t` with `t` a surjective translated homomorphism,
  `IsAlbaneseHom.exists_surjective`), giving `Over.exists_isAlbaneseHom_iff`. The converse
  direction does not use that `K` is algebraically closed. A direct proof of (b) from an
  Albanese morphism, writing `γ = a ≫ t_γ` and comparing `deg q · deg t_γ = deg t_α`, does not
  work on its own: `t_γ : Alb ⟶ C` has degree `0` (an infinite extension) when
  `dim C < dim Alb`.
- **T₁ (Albanese of an abelian variety).** `IsAlbaneseMap` for `id : A ⟶ A` restricted to
  morphisms: needs only L3–L5, L12. First real theorem about the universal property.
  **staging**: `AlgebraicGeometry.IsAlbaneseHom` is the universal property of `IsAlbaneseMap`
  with morphisms in place of rational maps, and `AlgebraicGeometry.IsAlbaneseHom.id` says that
  `𝟙 A` has it, over an algebraically closed field. The rational-map version
  `IsAlbaneseMap A A (𝟙 A.left).toRationalMap` needs Weil's extension theorem L6.
- **T₂ (characteristic 0).** T for `char k = 0` along route D, where the separability issues of
  L8 and L10 disappear. **staging** for morphisms out of projective varieties
  (`Over.exists_isAlbaneseHom_of_iso_proj`, stage 14).

## 5. Proposed stages (each ends in sorry-free code)

1. **Foundations of abelian varieties and rational maps (done).** `IsAbelianVariety`
   with commutativity, smoothness, integrality, separatedness, base change;
   `IsTranslatedHom`, `IsAlbaneseMap`; morphisms are determined by and recovered from rational
   maps defined everywhere (L6c). Mirror files
   `MathlibStaging/AlgebraicGeometry/Group/Abelian.lean`,
   `MathlibStaging/AlgebraicGeometry/Birational/RationalMap.lean`.
2. **Formal universal property (L12, L2' products, formal half of L5) (done).** Translated
   homomorphisms are closed under composition and contain identities and homomorphisms;
   products of abelian varieties; uniqueness of Albanese maps up to unique isomorphism. No
   geometric input; new code in the mirror files above and in
   `MathlibStaging/AlgebraicGeometry/Geometrically/Reduced.lean`,
   `MathlibStaging/AlgebraicGeometry/Geometrically/Integral.lean`.
3. **Constant functions and rigidity (L3, L4) (done).** `Γ(X, 𝒪) = k` for proper varieties over
   an algebraically closed field, morphisms from proper varieties to affine ones are constant,
   rigidity lemma. New code in the mirror file
   `MathlibStaging/AlgebraicGeometry/AlgClosed/Basic.lean` and in the new file
   `MathlibStaging/AlgebraicGeometry/AlgClosed/Rigidity.lean`.
4. **Morphisms of abelian varieties (L5, T₁) (done).** Every morphism is a translated
   homomorphism; `Hom(A, B)` is an abelian group; the Albanese property of `id_A` for morphisms.
   New file `MathlibStaging/AlgebraicGeometry/AlgClosed/AbelianVariety.lean`; `IsAlbaneseHom` in
   `MathlibStaging/AlgebraicGeometry/Group/Abelian.lean`.
5. **Pointed universal property (L13) (done).** Evaluation of rational maps at points of their
   domain, translations of group schemes, and the pointed Albanese property; L5 for targets that
   are separated group schemes locally of finite type. Code in the mirror file
   `MathlibStaging/AlgebraicGeometry/Birational/RationalMap.lean`,
   `MathlibStaging/AlgebraicGeometry/Group/Abelian.lean` and
   `MathlibStaging/AlgebraicGeometry/AlgClosed/AbelianVariety.lean`.

   First ingredients of L7b in the mirror file
   `MathlibStaging/AlgebraicGeometry/IdealSheaf/Subscheme.lean`: reducedness and the underlying
   set of scheme-theoretic images.

6. **Images of homomorphisms (L7b) (done).** The image of a homomorphism of abelian varieties
   is an abelian variety, over any field. New file
   `MathlibStaging/AlgebraicGeometry/Group/Image.lean`; factorisation through closed immersions
   and geometric properties of scheme-theoretic images in mirror files under
   `MathlibStaging/AlgebraicGeometry/` (`IdealSheaf/Basic.lean`, `Morphisms/ClosedImmersion.lean`,
   `Morphisms/SchemeTheoreticallyDominant.lean`, `Morphisms/Proper.lean`,
   `Geometrically/{Reduced,Irreducible,Integral}.lean`) and under
   `MathlibStaging/CategoryTheory/Monoidal/Cartesian/` (`Grp.lean`, `Over.lean`).

7. **Dimension theory and abelian subvarieties (L7d, L7e) (done).** Krull dimension of integral
   extensions, of finitely generated algebras over a field (Noether normalisation, transcendence
   degree, tensor products), of irreducible closed subsets and open covers, and of integral
   schemes locally of finite type over a field; images, sums and ascending chains of abelian
   subvarieties. New files `MathlibStaging/RingTheory/KrullDimension/{Integral,FiniteType}.lean`,
   `MathlibStaging/AlgebraicGeometry/Dimension.lean`,
   `MathlibStaging/AlgebraicGeometry/Group/AbelianSubvariety.lean`; mirror files
   `MathlibStaging/Topology/{KrullDimension,Irreducible,Sets/Closeds}.lean`,
   `MathlibStaging/RingTheory/IntegralClosure/Algebra/Basic.lean`. Supporting instances
   (quasi-compactness and surjectivity of whiskerings and tensor products in `Over S`,
   properness of morphisms from proper to separated schemes, flatness of base changes over a
   field) moved to the mirrors `CategoryTheory/Monoidal/Cartesian/Over.lean`,
   `AlgebraicGeometry/Morphisms/{QuasiCompact,Proper,Flat}.lean` and
   `AlgebraicGeometry/PullbackCarrier.lean`.

8. **Products and generated abelian subvarieties (L7c, rest of L7d) (done).** Dimension of
   fibre products of varieties and of products of abelian varieties; the abelian subvariety
   generated by a morphism or a rational map, over any field. New file
   `MathlibStaging/AlgebraicGeometry/Group/Generated.lean`; additions to
   `MathlibStaging/AlgebraicGeometry/Dimension.lean` and
   `MathlibStaging/AlgebraicGeometry/Group/AbelianSubvariety.lean`, and to the mirrors
   `Topology/KrullDimension.lean`, `AlgebraicGeometry/Geometrically/Integral.lean`,
   `AlgebraicGeometry/Morphisms/{QuasiCompact,SchemeTheoreticallyDominant}.lean`.

9. **Products of candidates, isogeny degrees and the bounded case (L9, I1–I4, T₀) (done).**
   Functoriality of generated abelian subvarieties and products of generating morphisms; maps
   of function fields and degrees of dominant morphisms; birational morphisms are isomorphisms
   over a dense open; homomorphisms of abelian varieties of degree one are isomorphisms over an
   algebraically closed field; existence of Albanese morphisms under bounds on dimensions and
   degrees. New files `MathlibStaging/AlgebraicGeometry/Degree.lean`,
   `MathlibStaging/AlgebraicGeometry/AlgClosed/{Isogeny,Albanese}.lean`; mirror files
   `AlgebraicGeometry/{FunctionField,SpreadingOut,Restrict}.lean`; additions to
   `Group/{Generated,Abelian,AbelianSubvariety}.lean` and the mirrors
   `AlgClosed/Basic.lean`, `Geometrically/Integral.lean`.

10. **Sharpness of T₀, the degree bound, first differentials (L10, D7) (done).** Degrees of
    algebraic subextensions of finitely generated field extensions are bounded, hence so are the
    degrees of intermediate factors of a dominant morphism of varieties; bounded dimensions give
    bounded degrees, so an Albanese morphism exists if and only if the generated abelian
    varieties have bounded dimension. Kähler differentials: injectivity of the pullback along
    formally smooth extensions, bases of `Ω[L⁄k]` from separating transcendence bases, and the
    function-field versions for schemes. New files `MathlibStaging/AlgebraicGeometry/Kaehler.lean`;
    mirror files `FieldTheory/FinTrdeg.lean`, `RingTheory/Kaehler/JacobiZariski.lean`,
    `RingTheory/Smooth/Field.lean`; additions to `AlgebraicGeometry/Degree.lean`,
    `AlgClosed/Albanese.lean`, `Group/Generated.lean`.

11. **Differentials at points, invariant differentials (D2, D3, D5, D6 for sub-target (i))
    (done).** Kähler differentials of stalks over a field and their pullbacks along morphisms
    and specializations; freeness and rank of the differentials at every point of a smooth
    variety; stalks and differentials at points of fibre products; the translation-invariant
    differentials of an abelian variety over an algebraically closed field have dimension
    `dim G` and contain a basis over the function field. New file
    `MathlibStaging/AlgebraicGeometry/Group/InvariantDifferential.lean`; additions to
    `AlgebraicGeometry/Kaehler.lean` and the mirror `FieldTheory/FinTrdeg.lean` (linear
    disjointness form, degree bound without algebraicity), `Group/Generated.lean`.

12. **The dimension bound `dim B = dim_k V(g)` (sub-target (ii), D6 (a), (b), D8 up to D4)
    (done).** Injectivity of the restriction of differentials at a point to the generic point of
    an integral smooth scheme; invariant differentials of an abelian variety are regular at every
    point and additive, so they pull back along arbitrary morphisms; for a generating
    `g : X ⟶ B` in characteristic 0 the pullback of invariant differentials is injective, so
    `dim_k V(g) = dim B`; Albanese morphisms exist when the differentials regular at every point
    of `X` form a finite-dimensional space. New files
    `MathlibStaging/AlgebraicGeometry/Group/InvariantDifferentialPullback.lean` and
    `MathlibStaging/AlgebraicGeometry/Group/GeneratedDifferential.lean`;
    additions to `AlgebraicGeometry/Kaehler.lean` (stalk lemmas derived from mathlib's
    `smoothLocus` and `LocallyOfFiniteType.stalkMap`, equations instead of inseparability
    hypotheses) and `Group/InvariantDifferential.lean` (descriptive names, transitivity of
    translations on closed points, finite-dimensionality of the invariant differentials).

13. **Finiteness of regular differentials over two charts (D4a–D4f, projective route) (done).**
    Differentials regular at every point of an affine open come from its ring of sections, so
    regular differentials are those coming from every nonempty affine open; the derivatives of
    integral elements over an integrally closed domain have a common denominator; sections of
    `𝒪(N)` over two charts embed by traces into those on `ℙ^d`, which are polynomials of bounded
    degree; hence the differentials coming from two rings integral over the coordinate rings of
    two standard charts of `ℙ^d` form a finite-dimensional space, and `Ω¹_reg(X)` is
    finite-dimensional when `X` has two such affine opens. New file
    `MathlibStaging/RingTheory/Kaehler/ProjectiveCharts.lean`; new mirror
    `LinearAlgebra/Basis/Basic.lean`; additions to `AlgebraicGeometry/Kaehler.lean`,
    `Group/InvariantDifferentialPullback.lean` (also: `Over.regularLocus`, `valueAt`, one copy of
    the generic-point lemmas for projections) and the mirror `RingTheory/Smooth/Field.lean`
    (the basis of `Ω[L⁄k]` is `d yᵢ`).

14. **Chart data for projective varieties (D4g–D4j) (done).** Graded Noether normalization;
    homogeneous integral equations; the charts `S_(f)` of `Proj S` are integral over the
    coordinate rings of the charts of `ℙ^d`, generated by `x / f`, with `y / y₀` algebraically
    independent; the maps `S_(f) → k(X)` are injective and `k`-linear; regular differentials
    are invariant under isomorphisms; hence `Ω¹_reg(Proj S)` is finite-dimensional in
    characteristic 0 and projective varieties (`X ≅ Proj S`, `S` a graded domain of finite type
    generated in degree `1`) have Albanese morphisms over algebraically closed fields of
    characteristic 0. New files `MathlibStaging/RingTheory/GradedAlgebra/NoetherNormalization.lean`,
    `MathlibStaging/AlgebraicGeometry/ProjectiveSpectrum/RegularForms.lean`; new mirrors
    `RingTheory/GradedAlgebra/HomogeneousLocalization.lean`,
    `AlgebraicGeometry/ProjectiveSpectrum/Basic.lean`, `RingTheory/Adjoin/FG.lean`; additions to
    the mirror `RingTheory/IntegralClosure/Algebra/Basic.lean` and to
    `Group/InvariantDifferentialPullback.lean`.

15. **Plan for positive characteristic and general base fields; isogeny-maximal factorisations
    (§7, A1–A3) (done).** Isogeny-maximal generating morphisms (Serre's *morphismes maximaux*);
    bounded degrees of isogenies through which a generating morphism factors, with no dimension
    bound, over any field; every generating morphism factors through an isogeny-maximal one by an
    isogeny, over an algebraically closed field of any characteristic; Albanese morphisms from
    finite-dimensional regular differentials in every characteristic, given injectivity of the
    pullback of invariant differentials along isogeny-maximal morphisms. New file
    `MathlibStaging/AlgebraicGeometry/AlgClosed/MaximalIsogeny.lean`; additions to
    `Group/GeneratedDifferential.lean`.

16. **Base change to an algebraic closure; Albanese morphisms with a rational point over any
    field (§7B, B1–B3, B5 formal part, B6) (done).** Scheme-theoretic images of quasi-compact
    morphisms commute with flat base change; Krull dimension of schemes locally of finite type
    over a field is invariant under field extension; base change along `Spec L ⟶ Spec K` is
    faithful; generated abelian subvarieties and generating morphisms commute with base change;
    rigidity (L5) and degree-one isogenies (I4) over any field; the T₀ argument over any field
    with a rational point; an Albanese morphism over `K` whenever the base change to an
    algebraically closed extension has one, in particular when that base change is projective
    (characteristic 0). New files `MathlibStaging/AlgebraicGeometry/Group/BaseChange.lean`,
    `MathlibStaging/AlgebraicGeometry/AlgClosed/BaseChange.lean`; additions to the mirrors
    `AlgebraicGeometry/Morphisms/SchemeTheoreticallyDominant.lean`,
    `AlgebraicGeometry/Restrict.lean`, to `RingTheory/KrullDimension/FiniteType.lean`,
    `AlgebraicGeometry/Dimension.lean`, `AlgClosed/Isogeny.lean`, `AlgClosed/Albanese.lean` and
    `ProjectiveSpectrum/RegularForms.lean`.

17. **TB1 for projective varieties over any field of characteristic 0 (§7B, B5c) (done).** For an
    affine open `U` of `X` over `k` and a field extension `L`, the sections of `X_L` over the
    preimage of `U` are `L ⊗_k Γ(X, U)`; integrality over `k[u]` and algebraic independence of `u`
    carry over to `X_L`; hence the two-chart criterion of stage 13 applies to `X_L` with the
    preimages of two charts of `X`. Applied to the charts `D₊(y₀)`, `D₊(y_{i₀+1})` of `Proj S`
    from stage 14, this gives finiteness of the regular differentials of `(Proj S)_{k̄}` and an
    Albanese morphism with `x₀ ↦ 0` for `X ≅ Proj S` over `k`, `k` of characteristic 0, not
    necessarily algebraically closed: `Over.exists_isAlbaneseHom_of_point_of_iso_proj`. No base
    change of `Proj` or of homogeneous localizations is needed. New file
    `MathlibStaging/AlgebraicGeometry/ChartBaseChange.lean`; the chart data of `Proj S` is now the
    separate lemma `Proj.exists_chartData`; `Over.exists_isAlbaneseHom_of_pullback` no longer
    assumes the extension algebraically closed (`IsAlbaneseHom.exists_forall_topologicalKrullDim_le`
    holds over any field).

18. **The Albanese variety without a rational point (§7B, TB2-diff) (done).** Cocycles
    `ε : X ⊗ X ⟶ B` (`ε(x, y) ε(y, z) = ε(x, z)`) and their base change; torsors under group
    schemes (on mathlib's `ModObj`) and the difference cocycle of a morphism to a torsor; Albanese
    cocycles (the universal cocycle `δ : X ⊗ X ⟶ A = Alb⁰(X)`), constructed over any field
    without a rational point from a bound on the dimensions generated by cocycles; this bound
    comes from the Albanese morphism of `X_{k̄}`, so projective `X` over any field of
    characteristic 0 has an Albanese cocycle: `Over.exists_isAlbaneseCocycle_of_iso_proj`. With a
    rational point `x₀`, `x ↦ δ(x, x₀)` is an Albanese morphism. A torsor `P` with `α : X ⟶ P`
    whose differences are an Albanese cocycle is universal among morphisms to torsors
    (`IsAlbaneseTorsor`), by descent of morphisms along the fpqc covering `P ⊗ X ⟶ P`; the
    existence of such `P` is not proved in this stage (see stage 24). New files
    `MathlibStaging/AlgebraicGeometry/Group/Cocycle.lean`, `Group/Torsor.lean`,
    `AlgClosed/AlbaneseTorsor.lean`; additions to `ProjectiveSpectrum/RegularForms.lean`.

19. **Effective descent of affine schemes along flat morphisms (§8, D1a–D1d) (done).** Descent data
    on modules in comodule form (a counital, coassociative coaction `M → S ⊗_R M`); every descent
    datum along a flat `R → S` is effective, with descended module the equalizer
    `{m | c m = 1 ⊗ m}`; compatible maps descend; along faithfully flat maps the Amitsur complex is
    exact, so `R`-modules are equivalent to `S`-modules with descent data; the same for algebras;
    affine schemes with descent data are base changes. New files
    `MathlibStaging/RingTheory/Flat/FaithfullyFlat/EffectiveDescent.lean`,
    `.../EffectiveDescentExamples.lean`,
    `MathlibStaging/AlgebraicGeometry/EffectiveDescent/Affine.lean`.

20. **Galois descent of vector spaces and algebras (§8, D3a) (done).** `L ⊗_K L ≅ ∏_G L`,
    Speiser's lemma `L ⊗_K V^G ≅ V`, descent of equivariant maps, of algebras, and the comodule
    form of the descent datum of a semilinear action. New files
    `MathlibStaging/FieldTheory/Galois/Descent.lean`, `.../DescentExamples.lean`.

21. **Galois descent of schemes with a stable affine cover (§8, D3b) (done).** Semilinear
    actions on schemes over `Spec L`; the affine case; the descents of the stable affine opens
    glue (a locally directed colimit) to a `K`-scheme whose base change is `X`; equivariant
    morphisms correspond to morphisms of the descents; properties satisfying fpqc descent descend.
    Additions to D3a: `K`-linear and algebra versions of the descent of equivariant maps and the
    coaction formula. New files `MathlibStaging/AlgebraicGeometry/EffectiveDescent/Galois.lean`,
    `.../GaloisExamples.lean`.

22. **Stable affine covers from orbits (§8, D2's reduction) (done).** Prime avoidance gives a
    basic open through finitely many points; affine opens inside an affine open intersect in an
    affine open; hence a finite set of points whose translates lie in an affine open lies in a
    stable affine open, with no separatedness. Galois descent of schemes now only assumes a
    stable affine cover, which exists if every orbit lies in an affine open and for every base
    change `Y ×_k Spec L`; the isomorphism `X ≅ X₀ ×_k L` is equivariant, equivariant
    isomorphisms descend, and `k`-forms with equivariantly isomorphic base changes are
    isomorphic. New files `MathlibStaging/AlgebraicGeometry/EffectiveDescent/SemilinearAction.lean`
    (split off from `Galois.lean`), `MathlibStaging/RingTheory/Spectrum/Prime/Topology.lean`,
    `MathlibStaging/AlgebraicGeometry/AffineScheme.lean`,
    `MathlibStaging/AlgebraicGeometry/Morphisms/Separated.lean` (then `Morphisms/Affine.lean`).

23. **Finite sets of points of smooth group schemes lie in an affine open (§8, D5) (done).**
    Points with finite separable residue fields are dense in smooth schemes over any field, so
    every nonempty open has a point over a finite Galois extension; translating by such a point
    puts a finite set of points of a smooth, geometrically irreducible group scheme into an
    affine open after base change, and Galois descent brings the affine open back. Hence every
    semilinear action of a finite group on such a group scheme (e.g. a twisted action) has a
    stable affine cover. New files `MathlibStaging/RingTheory/Smooth/SeparablePoints.lean`,
    `MathlibStaging/AlgebraicGeometry/SeparablePoints.lean`,
    `MathlibStaging/AlgebraicGeometry/Group/AffineOpen.lean`, `.../AffineOpenExamples.lean`;
    the mirror `Morphisms/Affine.lean` became `Morphisms/Separated.lean`.

24. **The Albanese torsor without a rational point (§7B, C4; §8, D4) (done).** Twists of a smooth,
    geometrically irreducible group scheme `A` by Galois cocycles `c : Gal(L/k) → A(L)`: the twisted
    action `(a, s) ↦ (a · c_σ(s), σ s)` on `A_L` is semilinear, its descent is a torsor under `A`
    with an `L`-point and base change `A_L`; every cocycle `X ⊗ X ⟶ A` with a point over a finite
    Galois extension is the difference cocycle of a morphism to a twist. Hence TB2: projective `X`
    over a field of characteristic 0 has an Albanese torsor,
    `Over.exists_isAlbaneseTorsor_of_iso_proj` and, for `X` whose base change to `k̄` is projective,
    `Over.exists_isAlbaneseTorsor_of_pullback_iso_proj` (over any field given an Albanese cocycle
    and a point over a finite Galois extension: `IsAlbaneseCocycle.exists_isAlbaneseTorsor`). Points
    over finite Galois extensions exist over perfect fields
    (`exists_fromSpec_isGalois_of_perfectField`). New files
    `MathlibStaging/AlgebraicGeometry/Group/Twist.lean`, `.../TwistExamples.lean`; additions to
    `AlgebraicGeometry/SeparablePoints.lean`, `AlgClosed/AlbaneseTorsor.lean` and
    `ProjectiveSpectrum/RegularForms.lean`.

25. **Base change of the Albanese variety along finite Galois extensions (§7B, C6; §8, D6) (done).**
    A semilinear action of a group on a scheme `Y` over `L` induces one on the target of an Albanese
    cocycle of `Y`, by homomorphisms, the unique one making the cocycle equivariant (uniqueness of
    the Albanese variety, L12). The Galois descent of a group scheme with such an action is a group
    scheme (its points are the equivariant points over `L`), the descent of an abelian variety is an
    abelian variety (separatedness satisfies fpqc descent, geometric integrality descends along
    field extensions), and the Albanese cocycle of `X_L` descends to an Albanese cocycle of `X`.
    Hence, for `L/k` finite Galois, the base change of the Albanese cocycle of `X` is the Albanese
    cocycle of `X_L` whenever `X_L` has one (`IsAlbaneseCocycle.pullback_of_isGalois`; with a
    rational point, the Albanese morphism base-changes too:
    `IsAlbaneseCocycle.isAlbaneseHom_pullback_of_isGalois`), in particular in characteristic 0 for
    `X` with `X_{k̄}` projective (`Over.isAlbaneseCocycle_pullback_of_pullback_iso_proj`). New files
    `MathlibStaging/AlgebraicGeometry/AlgClosed/AlbaneseGalois.lean`,
    `.../AlbaneseGaloisExamples.lean`, `MathlibStaging/AlgebraicGeometry/Group/GaloisDescent.lean`,
    `.../GaloisDescentExamples.lean`, the mirror `Morphisms/FlatDescent.lean`; additions to the
    mirrors `Morphisms/Flat.lean` and `Geometrically/Integral.lean`, to
    `EffectiveDescent/SemilinearAction.lean` and to `ProjectiveSpectrum/RegularForms.lean`.

26. **Spreading out along cofiltered limits, affine case and morphisms (§7B, C6 (P1); EGA IV 8.8.2)
    (done, ~450 lines).** For a cofiltered diagram `{ Dⱼ }` of schemes with affine transition maps
    and `f : X ⟶ Dᵢ`, the base change `X ×_{Dᵢ} lim Dⱼ` is the limit of the `X ×_{Dᵢ} Dⱼ`
    (`isLimitBaseChangeCone`). Equalities between morphisms out of such base changes descend to a
    finite stage for quasi-compact `Dⱼ` (`exists_map_comp_eq_of_isLimit`), morphisms from them for
    qcqs `Dⱼ` (`exists_hom_of_isLimit`), and so do isomorphisms between base changes of finitely
    presented models (`exists_iso_of_isLimit`: two models become isomorphic at a finite stage).
    Finitely presented algebras over a filtered colimit of rings descend
    (`CommRingCat.exists_isPushout_of_isColimit_of_finitePresentation`), hence so do affine schemes
    of finite presentation over a cofiltered limit of affine schemes
    (`Scheme.exists_isPullback_of_isAffine_of_isLimit`). For a Galois extension `Ω/K` (e.g. `k̄/k`,
    `k` perfect), `Spec Ω` is the limit of the `Spec L` over the finite Galois subextensions
    (`FiniteGaloisIntermediateField.isLimitSpecCone`), so all of this applies to
    `Spec k̄ = lim Spec L`. New files: the mirrors
    `MathlibStaging/Algebra/Category/Ring/FinitePresentation.lean` and
    `MathlibStaging/AlgebraicGeometry/AffineTransitionLimit.lean` (upstreamable now: mathlib imports
    only), `MathlibStaging/AlgebraicGeometry/FiniteGaloisLimit.lean` and
    `.../FiniteGaloisLimitExamples.lean`. Models of non-affine schemes followed in stage 27.

27. **Spreading out of schemes, group schemes and cocycles; base change of the Albanese variety to
    `k̄` (§7B, C6 (P1d), (P1e), (P2); EGA IV 8.8.2 (ii)) (done, ~1500 lines).** For a cofiltered
    diagram `{ Dⱼ }` of qcqs schemes with affine transition maps, every qcqs scheme of finite
    presentation over `lim Dⱼ` has a qcqs model of finite presentation at a finite stage
    (`Scheme.exists_isPullback_of_isLimit`): models (`Scheme.LimitModel`) of two opens with
    quasi-compact intersection are glued along descended models of the intersection, made isomorphic
    at a later stage, as a pushout of open immersions (`LimitModel.exists_sup`). Group schemes
    descend as group schemes (`Over.exists_grpObj_of_isLimit`): unit, multiplication and inverse
    descend as morphisms, the group axioms hold after base change (`Functor.IsGrpObjInduced`) and
    hence at a later stage (`Over.exists_pullback_map_eq_of_isLimit`). For a Galois extension `Ω/K`,
    an abelian variety `B` over `Ω` with a cocycle on `X_Ω` comes from an abelian variety with a
    cocycle on `X_L` for a finite Galois `L` (`Over.exists_isCocycle_of_isGalois`; cocycle identity,
    properness and geometric integrality descend along the faithfully flat `Spec Ω ⟶ Spec L`), and
    the base change of an Albanese cocycle of `X` to `Ω` is an Albanese cocycle of `X_Ω` once every
    `X_L` has one (`IsAlbaneseCocycle.pullback_of_forall_finiteGaloisIntermediateField`), in
    particular in characteristic 0 for `X_{k̄}` projective
    (`IsAlbaneseCocycle.pullback_of_isAlgClosed_of_pullback_iso_proj`). New files: the mirrors
    `MathlibStaging/AlgebraicGeometry/Gluing.lean` (pushouts of two open immersions),
    `Morphisms/QuasiSeparated.lean`, `MathlibStaging/CategoryTheory/Comma/Over/Pullback.lean`
    (`Over.pullbackCompIso`), `MathlibStaging/CategoryTheory/Monoidal/Grp.lean` (induced group
    structures, `Functor.grpObjOfMap`) and `MathlibStaging/FieldTheory/Galois/Profinite.lean` (the
    colimit of finite Galois subextensions, moved from `FiniteGaloisLimit.lean`);
    `MathlibStaging/AlgebraicGeometry/Group/LimitDescent.lean`, `.../Group/FiniteGaloisLimit.lean`,
    `.../AlgClosed/AlbaneseGaloisLimit.lean` and `.../AlbaneseGaloisLimitExamples.lean`; additions
    to the mirror `AffineTransitionLimit.lean` (models, descent in terms of `Over.pullback`,
    `EventuallyAt`; `pullbackDiagram`/`pullbackCone` renamed to `baseChangeDiagram`/
    `baseChangeCone`) and to `Group/Cocycle.lean` (`IsCocycle.of_pullback`). The mirrors
    `AffineTransitionLimit.lean`, `Gluing.lean`, `Morphisms/QuasiSeparated.lean`,
    `Comma/Over/Pullback.lean`, `Monoidal/Grp.lean` and `FieldTheory/Galois/Profinite.lean` are
    upstreamable now (mathlib imports and each other only).

28. **Base change of the Albanese morphism and of the Albanese torsor (§7B, C6 (P3)) (done, ~250
    lines).** Module objects are transported along lax monoidal functors (`Functor.modObjObj`), and
    along monoidal functors between cartesian monoidal categories so is the condition that
    `(a, p) ↦ (a • p, p)` is an isomorphism (`Functor.isIso_leftSMul_obj`); hence torsors and their
    differences are stable under base change to a field (`Over.IsTorsor.pullback`,
    `Over.torsorDiffHom_pullback_map`), and a torsor with a point is isomorphic to the group
    (`Over.torsorIsoOfPoint`). If the base change `δ_L` of an Albanese cocycle is one of `X_L`, the
    base changes of the Albanese morphism and of the Albanese torsor are those of `X_L`
    (`IsAlbaneseCocycle.isAlbaneseHom_pullback_map`,
    `IsAlbaneseCocycle.isAlbaneseTorsor_pullback_map`); for finite Galois `L`
    (`IsAlbaneseCocycle.isAlbaneseTorsor_pullback_of_isGalois`) and for `k̄` in characteristic 0
    with `X_{k̄}` projective
    (`IsAlbaneseCocycle.isAlbaneseHom_pullback_of_isAlgClosed_of_pullback_iso_proj`,
    `IsAlbaneseCocycle.isAlbaneseTorsor_pullback_of_isAlgClosed_of_pullback_iso_proj`: also
    `P_{k̄} ≅ A_{k̄}` as torsors, turning `α_{k̄}` into the Albanese morphism of `X_{k̄}`). The
    theorems of stage 27 no longer assume `[Nonempty X]` (it follows from geometric integrality) and
    `[QuasiSeparated X.hom]` (`X` is Noetherian); spreading out of schemes and group schemes
    (`Scheme.exists_isPullback_of_isLimit`, `Over.exists_grpObj_of_isLimit`) takes relative
    quasi-compactness and quasi-separatedness. Renamed: `pullback_of_isGalois_of_forall` to
    `pullback_of_forall_finiteGaloisIntermediateField`,
    `IsAlbaneseCocycle.pullback_of_pullback_iso_proj` to
    `IsAlbaneseCocycle.pullback_of_isAlgClosed_of_pullback_iso_proj`,
    `FiniteGaloisIntermediateField.diagram`/`cocone`/`isColimitCocone` to
    `ringDiagram`/`ringCocone`/`isColimitRingCocone`. New mirrors
    `MathlibStaging/CategoryTheory/Monoidal/Mod.lean`, `.../Monoidal/Cartesian/Mod.lean`,
    `MathlibStaging/CategoryTheory/Filtered/Basic.lean` (`EventuallyAt`, moved from
    `AffineTransitionLimit.lean`) and `MathlibStaging/AlgebraicGeometry/Morphisms/FiniteType.lean`
    (with `Morphisms/QuasiCompact.lean` and `Morphisms/QuasiSeparated.lean`, the instances for
    `𝟙_ (Over S)` and `T ⊗ U` moved from `Group/LimitDescent.lean`);
    `Over.pullbackCompIso_eq_pullbackComp_symm` in the mirror `Comma/Over/Pullback.lean`;
    `Scheme.quasiSeparatedSpace_of_isLimit` in the mirror `AffineTransitionLimit.lean`; the instance
    `IsOpenImmersion ((span f g).map φ)` of the mirror `Gluing.lean` was dropped (mathlib has it in
    `AlgebraicGeometry/Limits.lean`).

29. **Separable points of geometrically reduced schemes; the torsor step over any field (§7B,
    imperfect `k` (i)) (done, ~320 lines, estimate was 400–800).** A nonempty scheme `X`
    geometrically reduced and locally of finite type over any field `k` has a point over a finite
    separable extension of `k` in every nonempty open
    (`exists_fromSpec_finite_isSeparable_of_geometricallyReduced`), hence over a finite Galois
    extension (`exists_fromSpec_isGalois_of_geometricallyReduced`, by normal closure). Route: the
    smooth locus is dense (`Scheme.Hom.dense_smoothLocus_of_geometricallyReduced`, the proof of
    mathlib's `dense_smoothLocus_of_perfectField` with the generic point of each irreducible
    component), since the generic point of an integral `X` is smooth
    (`Scheme.Hom.genericPoint_mem_smoothLocus_of_geometricallyReduced`): the sections over an
    affine open form a geometrically reduced `k`-algebra (`IsAffineOpen.isGeometricallyReduced`,
    from `GeometricallyReduced.isGeometricallyReduced` for `Spec A ⟶ Spec k`), so does its
    fraction field (`Algebra.IsGeometricallyReduced.of_isLocalization`), and a finitely generated
    geometrically reduced field extension is separably generated, hence formally smooth
    (`exists_isTranscendenceBasis_and_isSeparable_of_isGeometricallyReduced`,
    `Algebra.FormallySmooth.of_isGeometricallyReduced`). The input to mathlib's MacLane criterion
    (`exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType`) is that
    `p`-th powers of a `k`-linearly independent family stay independent
    (`Algebra.IsGeometricallyReduced.linearIndependent_pow`: take `p`-th roots of the coefficients
    in `k̄` and use that `k̄ ⊗[k] A` is reduced). Then D5's `Smooth.exists_fromSpec_isGalois`
    applies to the smooth locus. Wired in: the torsor step needs no perfectness
    (`IsAlbaneseCocycle.exists_isAlbaneseTorsor_of_geometricallyReduced`), so over any field an
    Albanese morphism of `X_L` for an extension `L` with an `L`-point of `X_L` gives an Albanese
    torsor of `X` (`Over.exists_isAlbaneseTorsor_of_pullback`, characteristic-free); the
    characteristic 0 theorems `Over.exists_isAlbaneseTorsor_of_iso_proj` and
    `Over.exists_isAlbaneseTorsor_of_pullback_iso_proj` use it instead of
    `exists_fromSpec_isGalois_of_perfectField`. New mirrors
    `MathlibStaging/RingTheory/Nilpotent/GeometricallyReduced.lean`,
    `MathlibStaging/FieldTheory/SeparablyGenerated.lean` and
    `MathlibStaging/AlgebraicGeometry/Morphisms/Smooth.lean`; additions to the mirrors
    `RingTheory/Smooth/Field.lean` and `AlgebraicGeometry/Geometrically/Reduced.lean` (also the
    instance `GeometricallyReduced (f ≫ g)` for an open immersion `f`); the examples of
    `SeparablePoints.lean` moved to `SeparablePointsExamples.lean`, and
    `AlgClosed/AlbaneseTorsorExamples.lean`. The mirrors `Nilpotent/GeometricallyReduced.lean`,
    `FieldTheory/SeparablyGenerated.lean` and `Smooth/Field.lean` are upstreamable now (mathlib
    imports and each other only).

30. **Characteristic `p`, first stage: separable Noether normalization and normalization (§7A,
    A5, A6, A7) (done, ~1450 lines, estimate was 800–1700; A7 alone ~850 against its estimate
    of 200–500).** A5:
    `GradedAlgebra.exists_algebraicIndependent_forall_isIntegral_isSeparable` (new file
    `RingTheory/GradedAlgebra/SeparableNoetherNormalization.lean`; a relation of minimal degree has
    a nonvanishing partial derivative over a perfect field, so a generic projection point makes the
    eliminated generator a simple root), wired into `Proj.exists_chartData_isSeparable` and
    `Proj.finiteDimensional_regularForms` (now `[PerfectField k] [Infinite k]`). A6:
    `Over.finiteDimensional_regularForms_of_finiteDimensional` with `[PerfectField k]`. With A3:
    `Over.exists_isAlbaneseHom_of_iso_proj_of_injective` over `k = k̄` of any characteristic. A7:
    `Over.exists_isAlbaneseHom_of_isDominant_of_injective` (dominant covers), the normalization of
    an integral scheme (`Scheme.normalization`, birational; new mirror
    `AlgebraicGeometry/Normalization.lean`), `Over.normalization` geometrically integral, integral
    charts (`Scheme.Hom.IsIntegralChart`) and their pullback, finite type and finite regular forms
    of `X^ν` for projective `X` (new file `AlgebraicGeometry/ProjectiveSpectrum/Normalization.lean`
    with `NormalizationExamples.lean`), and the assembly
    `Over.exists_isAlbaneseHom_of_iso_proj_of_injective_normalization`: in characteristic `p` the
    projective case is reduced to A4 for `X^ν`. Smaller additions: `Away.mk_smul`, `Away.mk_sub`,
    `Away.mk_ne_zero` (mirror `RingTheory/GradedAlgebra/HomogeneousLocalization.lean`),
    `Over.IsGenerating.comp_of_isDominant`. Next stages: A4e, A4a, A4b, A4c-1, A4c-2, A4d, A4f,
    A8, in this order (§7A).

31. **Characteristic `p`, second stage: Rem. 1 for the normalization and the Lie algebra of an
    abelian variety (§7A, A4e, A4a) (done, ~1000 lines added, ~720 of them new material and the rest
    moved; estimate was 650–1100).** A4e (new material in the mirror
    `AlgebraicGeometry/Normalization.lean`): the sections of a relative normalization over the
    preimage of an affine open are integrally closed when those of the source are
    (`Scheme.Hom.isIntegrallyClosed_normalization_preimage`); the normalization of an integral
    scheme has integrally closed stalks (`Scheme.isIntegrallyClosed_stalk_normalization`) and
    integrally closed sections over every nonempty affine open
    (`Scheme.isIntegrallyClosed_normalization_of_isAffineOpen`, via
    `IsAffineOpen.isIntegrallyClosed_of_isIntegrallyClosed_stalk`); Serre's Rem. 1 for `X^ν`
    (`Scheme.exists_germToFunctionField_normalization_eq_of_pow`, from
    `IsAffineOpen.exists_germToFunctionField_eq_of_pow`). A4a: in the new mirror
    `RingTheory/Derivation/Basic.lean`, the Leibniz rule for iterates (`Derivation.iterate_map_mul`)
    and the `p`-th power of a derivation in exponential characteristic `p`
    (`Derivation.iterateExpChar`, with `iterateExpChar_smul` and `iterateExpChar_add` for commuting
    derivations); in the new file `AlgebraicGeometry/Group/InvariantDerivation.lean`, the Lie
    algebra `InvariantDerivation.invariant G` of translation-invariant derivations of `k(G)`, the
    pairing with invariant differentials (`Over.kaehlerStalkPairing`, constant on invariant pairs:
    `exists_algebraMap_eq_kaehlerStalkPairing`), its perfectness (`pairingEquiv : t_G ≃ (s_G)^*`),
    `finrank_invariant` (`dim t_G = dim G`), Serre's Lemme 2 (`lie_eq_zero`, instance
    `IsLieAbelian`), stability under `D ↦ D^p` (`iterateExpChar_mem`) and the Frobenius-semilinear
    `p`-map (`pMap`). The proof of Lemme 2 needs no `Ω²`: on `k(G × G)` the derivations `D₁`, `E₂`
    acting on one factor each (`prodDerivation`, defined on the basis of pullbacks of invariant
    differentials) commute, and the additivity `μ^* ω = pr₁^* ω + pr₂^* ω` makes them `μ`-related to
    `D` and `E` (`prodDerivation_mul`). Also: the general lemmas of stage 30 moved to mirrors
    (`isDomain_tensorProduct_of_isFractionRing` to `RingTheory/Localization/BaseChange`,
    `MvPolynomial.IsHomogeneous.aeval_mem_ideal` to `RingTheory/MvPolynomial/Homogeneous`,
    `IsSeparable.of_aeval_derivative_ne_zero` to `FieldTheory/Separable`,
    `MvPolynomial.derivative_aeval` to `Algebra/MvPolynomial/PDeriv`); shared helpers
    `Over.isIntegral_proj_of_iso`, `Algebra.IsIntegral.of_adjoin_range_eq_top`, `map_chartCoord`;
    `Over.exists_isAlbaneseHom_of_iso_proj_of_injective_normalization'` (without the instance
    `LocallyOfFiniteType (Over.normalization X).hom`);
    `Over.exists_isAlbaneseHom_of_charts_of_isSeparable` (the chart criterion without `[CharZero
    k]`). Finite fields are excluded from A5 (the docstring of
    `GradedAlgebra.exists_algebraicIndependent_forall_isIntegral_isSeparable` says why and how to
    recover them). Next: A4b, A4c-1, A4c-2, A4d, A4f, A8.

32. **Characteristic `p`, third stage: the kernel of `γ^*` is stable under the Cartier operator
    (§7A, A4b) (done, ~850 lines added, ~740 of them new material; estimate was 700–1100).** In
    the new file `RingTheory/Derivation/Hochschild.lean`: the `p`-curvature of a rank one
    connection, `(D + s)^p 1 = s^p + D^{p-1} s` (`Derivation.iterate_add_mul_one`), the
    coefficientwise derivation of multivariate polynomials (`Derivation.mvPolynomialMapCoeffs`),
    the iterates `D^α` of pairwise commuting derivations (`Derivation.mvIterate`), and Hochschild's
    formula `(∑ cᵢ Dᵢ)^p = ∑ cᵢ^p Dᵢ^p + ∑ (∑ cᵢ Dᵢ)^{p-1}(cᵢ) Dᵢ` in a relative form along a ring
    homomorphism (`Derivation.iterate_apply_ringHom_eq`, `Derivation.iterateExpChar_sum_smul`,
    `Derivation.iterateExpChar_smul_self`). In the new file
    `AlgebraicGeometry/Group/CartierKernel.lean`: the Cartier operator on invariant differentials
    (`InvariantDerivation.cartier`, the transpose of the `p`-map, with Serre's Lemme 4
    `pairing_cartier_pow`), the stability of `ker γ^*` under it for dominant `γ`
    (`pullbackAt_cartier_eq_zero`), and the restricted Lie subalgebra `n = (ker γ^*)^⊥`
    (`pullbackOrthogonal`, `pMap_mem_pullbackOrthogonal`, `pullbackOrthogonal_eq_top_iff`), with
    `CartierKernelExamples.lean`. No `p`-bases are needed (and the planned `p`-basis lemma is
    false, see A4b). Also: `ExpChar.sum_antidiagonal_choose_nsmul` moved to the new mirror
    `Algebra/CharP/Lemmas.lean`; the `iterateExpChar` lemmas take `[CommSemiring R]`;
    `Over.kaehlerStalkPairing` is a linear equivalence; `@[simp]` on
    `Over.stalkMapOfSpecializes_algebraMap`; `semilinearMap_eq_of_invariantBasis` via
    `Module.Basis.ext`; the instance `(pairing G).IsPerfPair`; an example tying Serre's condition
    for `X.normalization` (A4e) to `Over.normalization X`. Next: A4c-1, A4c-2, A4d, A4f, A8.

33. **Characteristic `p`, fourth stage: Jacobson's correspondence (§7A, A4c-1) (done, ~770
    lines added, ~640 of them in the new file; estimate was 2000–3500).** Pure field theory,
    upstreamable, in the new file `FieldTheory/PurelyInseparable/Jacobson.lean`: the constants
    `IntermediateField.constants S` of a set of derivations, the derivations
    `IntermediateField.derivations E` vanishing on `E` (a `K`-subspace of `Der_k(K)`), the
    predicate `Derivation.IsRestrictedLieSubmodule p 𝔤`, and for intermediate fields with
    `K^p ⊆ E` and `[K : E]` finite and finite-dimensional restricted `𝔤`: `K^{Der_E(K)} = E`
    (`IntermediateField.constants_derivations`), `Der_{K^𝔤}(K) = 𝔤`
    (`Derivation.IsRestrictedLieSubmodule.derivations_constants`), the degree formula
    `[K : K^𝔤] = p^{dim_K 𝔤}` (`Derivation.IsRestrictedLieSubmodule.finrank_constants`,
    `IntermediateField.finrank_eq_pow_finrank_derivations`) and the correspondence itself
    (`IntermediateField.jacobsonOrderIso`,
    `IntermediateField.jacobsonOrderIsoOfFiniteDimensional`).
    For A4c-2: `Derivation.isRestrictedLieSubmodule_span` (by Hochschild's formula) and
    `IntermediateField.constants_span`. Also: `Derivation.iterate_mul_of_apply_eq_zero` and the
    generalized `Derivation.iterate_mul_algebraMap` in the `RingTheory/Derivation/Basic.lean`
    mirror, `pullbackOrthogonal` for irreducible (not necessarily integral) sources, examples
    for `pullbackAt_cartier_eq_zero` and `pairing_cartier_pow`. Next: A4c-2, A4d, A4f, A8.

34. **Characteristic `p`, fifth stage: the height one quotient, first part (§7A, A4c-2) (done,
    ~1050 lines added, ~730 of them in the new file
    `AlgebraicGeometry/Group/HeightOneQuotient.lean`; estimate for all of A4c-2 was
    1500–3000).** (The declaration names below are those of stage 34; stage 35 generalizes the
    construction and renames them.) For an abelian variety `A` over `k = k̄` of
    characteristic `p` and a `k`-subspace `n` of `t_A` stable under the `p`-map:
    - *the field `E = k(A)^n`*: `k`-independent invariant derivations are `k(A)`-independent
      (`InvariantDerivation.linearIndependent_val`, by the coordinates `⟨D, ωᵢ⟩` in the basis
      `invariantBasis A` and mathlib's `linearIndependent_algebraMap_comp_iff`), so the
      `k(A)`-span `InvariantDerivation.span A n` has dimension `dim_k n`
      (`InvariantDerivation.finrank_span`) and meets `t_A` in `n`
      (`InvariantDerivation.val_mem_span_iff`); the constants `InvariantDerivation.constants A n`
      contain `k(A)^p` and are translation-invariant
      (`InvariantDerivation.translationFun_mem_constants`); by A4c-1,
      `[k(A) : E] = p^{dim_k n}` (`InvariantDerivation.finrank_constants`),
      `Der_E(k(A)) = k(A)·n` (`InvariantDerivation.derivations_constants`), and `n ↦ E` is an
      order embedding into the dual order (`InvariantDerivation.constants_le_constants_iff`,
      `constants_injective`);
    - *the scheme `B = A / n`*: not a normalization (mathlib has no normality of smooth schemes,
      which the normalization of `A^{(p)}` in `E` would need), but the relative gluing
      (`Scheme.AffineZariskiSite.relativeGluingData`) of the spectra of the rings
      `Γ(A, U)^n` of sections with constant germs (`InvariantDerivation.constantsSubring`,
      `constantsPresheaf`) over the affine opens of `A`. They form a quasi-coherent algebra over
      `A` through the Frobenius `f ↦ f^p` (`frobeniusConstants`; `frobeniusOfNatCastEqZero` in
      the `Algebra/CharP/Lemmas.lean` mirror, a ring hom also on the zero ring), since
      `Γ(D(r))^n = Γ(U)^n[1/r^p]` (`isLocalizationAway_constantsSubring`). So
      `InvariantDerivation.quotientScheme n p`, with `quotient A n p : Over (Spec k)` (structure
      map from `k → Γ(U)^n`, `quotientHom`) and the quotient morphism
      `InvariantDerivation.toQuotient : A ⟶ quotient A n p` (glued from
      `Spec Γ(U) ⟶ Spec Γ(U)^n` over the colimit presentation
      `Scheme.AffineZariskiSite.isColimitCocone` of `A`);
    - *properties*: `A ⟶ B` is injective (followed by the structure map of the gluing it is the
      Frobenius, the identity on points: `toBase_toQuotientScheme_apply`) and surjective (lying
      over, `Γ(U)` is integral over `Γ(U)^n`); `B` is integral; `Frac Γ(U)^n = E`
      (`isFractionRing_constantsSubring`); and **the degree of `A ⟶ B` is `p^{dim_k n}`**
      (`InvariantDerivation.degree_toQuotientScheme`), via the charts and the new general lemmas
      `Scheme.Hom.degree_eq_one_of_isOpenImmersion` and `degree_SpecMap` (degree of
      `Spec S ⟶ Spec R` = degree of the fraction fields) in `AlgebraicGeometry/Degree.lean`.
    Also the #70 review nits: `Derivation.IsRestrictedLieSubmodule` (was
    `Submodule.IsRestrictedLie`), `Derivation.evalLinearMap` and
    `Derivation.iterate_pow_self_of_apply_eq_one` moved to the `RingTheory/Derivation/Basic.lean`
    mirror and `Derivation.commutator_smul_left/right` to the new mirror
    `RingTheory/Derivation/Lie.lean`, `IntermediateField.mem_bot_iff_mem`, `constants_bot`
    proved directly. Next: the rest of A4c-2 (group law, see A4c-2 in §7A), A4d, A4f, A8.

35. **Characteristic `p`, sixth stage: the height one quotient, second part (§7A, A4c-2, the
    generalization, steps 1–2 of the plan there and part of step 5) (done, ~590 net lines: ~1190
    added, ~600 moved or removed; ~850 in the new file `AlgebraicGeometry/HeightOneQuotient.lean`;
    the estimate for steps 1 and 2 was 700–1200).**
    - *Generalization*: the construction of stage 34 now works for any integral scheme `X` whose
      function field `K` has characteristic `p` and any subfield `E ⊆ K` containing `K^p`
      (`AlgebraicGeometry.heightOneQuotient E hE`, `toHeightOneQuotient E hE : X ⟶ X / E`, with
      `HeightOneQuotient.subring E U` = `Γ(X, U)^E`, `HeightOneQuotient.presheaf`, `frobenius`,
      `glueData`, the charts `HeightOneQuotient.chart E hE hU : Spec Γ(X, U)^E ⟶ X / E`; the
      argument order is always `E hE`, with `p` implicit). The abelian variety case is the
      specialization to `E = k(A)^n` (`InvariantDerivation.heightOneQuotient A n p :
      Over (Spec k)`, `InvariantDerivation.toHeightOneQuotient n p`), with less generic names
      `InvariantDerivation.functionFieldSpan`, `constantsField`, `invariantCoordinates`
      (were `span`, `constants`, `coordinates`) and a local `CharP` instance
      `InvariantDerivation.charP_functionField`.
    - *Structure (step 1)*: the preimage of the chart `Spec Γ(X, U)^E` is `U`, as a pullback
      square (`HeightOneQuotient.isPullback`, from `toBase ∘ π` being the identity on points);
      so local-at-target properties of `π` reduce to `Spec Γ(U) ⟶ Spec Γ(U)^E`
      (`HeightOneQuotient.of_SpecMap_presheafι`): `π` is integral, hence a homeomorphism
      (`HeightOneQuotient.isHomeomorph`), and finite as soon as `X` is locally of finite type over
      a base that `X / E` maps to (`HeightOneQuotient.isFinite`). `X / E` is locally of finite
      type over a noetherian `R` if `X` is (Artin–Tate, mathlib's `fg_of_fg_of_fg`;
      `HeightOneQuotient.locallyOfFiniteType_liftSpec`). On sections, `π` is injective
      (`HeightOneQuotient.app_injective`) with image in the sections with germs in `E`
      (`HeightOneQuotient.app_mem_subring`, from `functionFieldMap_mem`: `k(X / E) ⟶ K` lands in
      `E`). Not done: surjectivity onto `Γ(π⁻¹ W)^E` for opens `W` other than the charts (not
      needed so far).
    - *Universal property (step 2)*: a morphism `g : X ⟶ Y` to a separated scheme such that the
      functions `g^* s` have germs in `E` factors uniquely through `π`
      (`HeightOneQuotient.lift`, `toHeightOneQuotient_lift`, `lift_unique`, `hom_ext`; for affine
      `Y` without separatedness: `HeightOneQuotient.liftSpec`). The construction glues
      `Spec Γ(U)^E ⟶ Spec Γ(Y, V) ⟶ Y` over the charts with `U ⊆ g⁻¹ V`
      (`HeightOneQuotient.LiftIndex`, `liftCover`); agreement on overlaps is checked after base
      change along the surjective `π` (`HeightOneQuotient.IsLift`, `IsLift.ext`, `IsLift.comp`,
      by mathlib's `ext_of_isDominant_of_isSeparated`). The condition is also necessary
      (`HeightOneQuotient.comp_app_mem_subring`). The plan's "separated" is made precise as:
      targets are separated schemes (`Y.IsSeparated`; over `k`, `IsSeparated Y.hom`).
    - *Separated and proper (part of step 5)*: `X / E` is separated over every base over which
      `X` is (`HeightOneQuotient.isSeparated`: the diagonal of `X / E` is the image of the
      diagonal of `X` under the universally closed `π ×_S π`, mathlib's
      `MorphismProperty.pullbackMap`), and proper if moreover locally of finite type
      (`HeightOneQuotient.isProper`). For an abelian variety: `A / n` is proper and of finite type
      over `k`, `A ⟶ A / n` is finite and a homeomorphism of degree `p^{dim_k n}`, and morphisms
      over `k` to separated `k`-schemes factor (`InvariantDerivation.lift`,
      `InvariantDerivation.hom_ext`).
    - #71 review nits: `Scheme.Hom.isDominant_of_isOpenImmersion` is an instance (open
      immersions with nonempty source into irreducible schemes), so
      `Scheme.Hom.degree_eq_one_of_isOpenImmersion` has no `IsDominant` hypothesis;
      `degree_SpecMap` is now `Scheme.Hom.degree_SpecMap_eq_finrank` (after mathlib's
      `Scheme.Hom.finrank_SpecMap_eq_finrank`); a docstring for `Scheme.Hom.degree_congr`;
      `@[simp]` on `IntermediateField.mem_bot_iff_mem`; blueprint lines over 100 characters
      wrapped. Next: steps 3–5 of A4c-2 (products, group law, abelian variety and tangent
      kernel), A4d, A4f, A8.

36. **Characteristic `p`, seventh stage: the height one quotient, third part (§7A, A4c-2, steps
    1 and 3–5; A4c-2 is now complete) (done, ~1830 net lines: ~400 in
    `AlgebraicGeometry/HeightOneQuotient.lean`, ~480 in the new file
    `AlgebraicGeometry/HeightOneQuotientProduct.lean`, ~780 in the new file
    `AlgebraicGeometry/Group/HeightOneQuotientGroup.lean`, ~110 in the mirrors
    `RingTheory/Flat/Equalizer.lean` and `RingTheory/Localization/BaseChange.lean`, the rest
    examples; the estimate was 1250–2200).**
    - *Sections (step 1)*: the sections of `X / E` over every open `W` are the sections of `X`
      over `π⁻¹ W` with germs in `E` (`HeightOneQuotient.exists_app_eq`, `range_app`,
      `appRingEquiv`): on the charts this is the definition (`chartSection`,
      `appLE_chartSection`), and chart sections glue since `π` is injective on sections. Every
      element of `E` is a quotient of pullbacks of functions on `X / E`
      (`HeightOneQuotient.exists_germ_app_eq_mul`).
    - *No separatedness*: a surjective morphism injective on all sections is an epimorphism
      (`Scheme.Hom.epi_of_surjective_of_injective_app`), and so is its base change along an
      open immersion (`Scheme.Hom.epi_pullback_snd`). So `π` is an epimorphism, `hom_ext` holds
      for every target, and the gluing in `HeightOneQuotient.lift` works for every target scheme
      (`IsLift.ext` along open immersions). The #72 nit on `isSeparated_left` is resolved by the
      general `Scheme.isSeparated_of_isSeparated` (not in mathlib) in the
      `Morphisms/Separated.lean` mirror; it is no longer needed by the universal property.
    - *Recognition*: a morphism `h : X ⟶ Z` which, over an affine open cover of `Z` with affine
      preimages, is injective on sections with image the sections with germs in `E` induces
      `X / E ≅ Z` (`HeightOneQuotient.isIso_lift`; the germ condition everywhere follows from
      the cover, `app_mem_subring_of_iSup_eq_top`).
    - *Products (step 3)*: for integral `X`, `Y` over `k` with `X ×ₖ Y` integral, sections of
      `X ×ₖ Y` over `U ×ₖ V` are `Γ(U) ⊗[k] Γ(V)` (`exists_algEquiv_tensorProduct_pullback`, from
      mathlib's `isIso_pushoutSection_of_isAffineOpen`), and if `G ⊆ k(X × Y)` contains the
      pullbacks of `E`, `F` and its constants on `U ×ₖ V` are generated by `Γ(U)^E` and
      `Γ(V)^F`, then `(X ×ₖ Y) / G ≅ X / E ×ₖ Y / F`
      (`HeightOneQuotient.isIso_lift_prodMap`, `prodIso`; injectivity by flatness,
      `injective_prodMap_appLE`). For an abelian variety, `G = k(A × A)^{n ⊕ n}` is the field of
      constants of `fstDerivation D`, `sndDerivation D` (`prodDerivation` acting on one factor,
      `prodConstantsField`), and the hypothesis is
      `InvariantDerivation.mem_closure_of_mem_subring_prodConstantsField`: `k(A) ⊗[k] Γ(V)`
      embeds into `k(A × A)` (`injective_of_injective_comp_map_algebraMap`, a localization
      argument), `D ⊗ 1` is `fstDerivation D` there, and kernels of finitely many linear maps
      commute with tensor products over a field (`mem_range_rTensor_iInf_ker`,
      `mem_range_lTensor_iInf_ker`). This gives `prodHeightOneQuotientIso`.
    - *Group law (step 4)*: `μ_A^*` preserves the constants (`prodDerivation_mul`,
      `mulMap_mem_prodConstantsField`), so `μ_A` descends (`InvariantDerivation.mul`,
      `tensorHom_mul`); the inverse descends since invariant derivations anticommute with it
      (`derivation_invMap`, from `ι^* ω = -ω`, `kaehlerStalkMap_inv_invariantBasis` via
      `pullbackAt_inv`). The axioms are checked after composing with products of `π`, which are
      epimorphisms: `π` is scheme-theoretically dominant (mathlib's
      `IsSchemeTheoreticallyDominant`), which together with surjectivity and quasi-compactness is
      stable under flat base change, hence under `▷`, `◁` and `⊗ₘ` over `k`
      (`epi_of_isSchemeTheoreticallyDominant`). Instances `MonObj`, `GrpObj` on
      `heightOneQuotient A n p` and `IsMonHom (toHeightOneQuotient n p)`.
    - *Abelian variety and tangent kernel (step 5)*: `X / E` over a field is geometrically
      integral if `X` is (`HeightOneQuotient.geometricallyIntegral`: base changes of `π` are
      surjective and scheme-theoretically dominant, so the fibres are irreducible and reduced),
      so `IsAbelianVariety (heightOneQuotient A n p)` (smoothness is mathlib's
      `smooth_of_grpObj`). The kernel of the tangent map is `n`
      (`pairing_pullbackAt_toHeightOneQuotient_eq_zero_iff`): an invariant derivation pairs
      trivially with all `π^* ω`, `ω ∈ s_B`, iff it kills `k(B) = k(A)^n` (the invariant
      differentials of `B` form a basis of `Ω[k(B)⁄k]`), iff it lies in `n` (A4c-1). The tangent
      map itself is not defined as a linear map; the kernel is stated through the duality
      `t ≅ s^*`.
    - *Not needed*: radicial / universal homeomorphism of `π` (step 2 of the plan): products use
      flat base change of scheme-theoretic dominance instead.
    - #72 nits: the module docstring states what is proved about sections;
      `degree_SpecMap_eq_finrank` is now in the `AlgebraicGeometry` namespace (dot notation never
      applied to `Scheme.Hom.degree_SpecMap_eq_finrank`); the `invariantCoordinates` docstring is
      fixed. Next: A4d, A4f, A8.

37. **Characteristic `p`, eighth stage: Serre's criterion and the Albanese variety in
    characteristic `p` (§7A, A4d, A4f, A8, and A4b for non-dominant `γ`) (done, ~1590 net lines,
    ~1300 of them in the new files `AlgebraicGeometry/Frobenius.lean`,
    `AlgebraicGeometry/FrobeniusQuotient.lean`, `AlgebraicGeometry/Group/InvariantDerivationRegular.lean`,
    `AlgebraicGeometry/AlgClosed/SerreCriterion.lean` and
    `AlgebraicGeometry/ProjectiveSpectrum/AlbaneseCharP.lean`, the rest examples, the
    `CartierKernel.lean` generalization and the cleanups below; estimate was 700–1400 plus ~100 for
    A8).**
    - *Regularity of invariant derivations* and *A4b for every `γ`*: see the A4b entry of §7A.
    - *A4d*: the absolute Frobenius of schemes, the Frobenius quotient `X / k(X)^p` with its
      universal property and its identification with `X` under Serre's condition
      `Over.IsPowClosed`, and the factorization criterion
      `InvariantDerivation.app_mem_subring_frobeniusField`; see the A4d entry of §7A.
    - *A4f*: `InvariantDifferential.injective_pullbackAt_of_isIsogenyMaximal`, by twisting
      `B = C / n` along the Frobenius of `Spec k`; see the A4f entry of §7A.
    - *A8*: `Over.exists_isAlbaneseHom_of_iso_proj_of_charP`,
      `Over.exists_isAlbaneseHom_of_iso_proj_of_isAlgClosed`, and over any field of
      characteristic `p` with `X_{k̄}` projective the TB1, TB2-diff and TB2 statements
      `Over.exists_isAlbaneseHom_of_pullback_iso_proj_of_charP`,
      `Over.exists_isAlbaneseCocycle_of_pullback_iso_proj_of_charP`,
      `Over.exists_isAlbaneseTorsor_of_pullback_iso_proj_of_charP`; in every characteristic
      `Over.exists_isAlbaneseCocycle_of_pullback_iso_proj_of_isAlgClosed`, so the C6 statements
      `IsAlbaneseCocycle.pullback_of_isAlgClosed_of_pullback_iso_proj`,
      `isAlbaneseHom_pullback_of_isAlgClosed_of_pullback_iso_proj` and
      `isAlbaneseTorsor_pullback_of_isAlgClosed_of_pullback_iso_proj` drop `[CharZero K]`.
    - #73 nits: the general facts about products over a field (the `▷`, `◁`, `⊗ₘ` instances for
      `IsSchemeTheoreticallyDominant`, `QuasiCompact`, `Surjective`, and
      `Over.epi_of_isSchemeTheoreticallyDominant`) moved from the `InvariantDerivation` namespace
      to `AlgebraicGeometry.Over` in `HeightOneQuotient.lean` (the two `isPullback_whisker*_left`
      lemmas were duplicates of `CategoryTheory.Over.isPullback_whiskerRight_left` and
      `isPullback_whiskerLeft_left` and are removed); renames
      `IsFractionRing.exists_mul_tmul_one_eq_map`,
      `IsFractionRing.injective_of_injective_comp_tensorProductMap`,
      `LinearMap.mem_range_rTensor_iInf_ker`, `LinearMap.mem_range_lTensor_iInf_ker`,
      `Scheme.Hom.epi_pullback_snd`; the direction `D ∈ n ⇒ ⟨D, π^* ω⟩ = 0` without the
      restrictedness hypothesis is `pairing_pullbackAt_toHeightOneQuotient_eq_zero`; new examples
      for `prodIso`, `exists_algEquiv_tensorProduct_pullback`, `Scheme.isSeparated_of_isSeparated`
      (mathlib only has the instance `IsSeparated.isSeparated_terminal_from`, not this form) and
      `IsFractionRing.injective_of_injective_comp_tensorProductMap`. `HeightOneQuotient.IsLift.ext`
      changed in stage 36: it needs only an open immersion `c`, since the base change of the
      quotient morphism along an open immersion is an epimorphism.

38. **Projectivity over the base field and the separable closure (§7B, B5b, C6, C7a) (done).**
    - *B5b*: `Proj` commutes with flat base change. On the charts,
      `HomogeneousLocalization.Away.baseChangeEquiv : S ⊗[R] A_(f) ≃ₐ[S] (S ⊗[R] A)_(1 ⊗ f)` for
      `S` flat over `R` and `f` homogeneous (mirror `RingTheory/GradedAlgebra/TensorProduct.lean`;
      injectivity through `S ⊗[R] A_f ≅ (S ⊗[R] A)_(1 ⊗ f)` and flatness, surjectivity on the
      generators `s ⊗ a / fⁿ`), so `Proj.isPullback_baseChangeMap` (new file
      `AlgebraicGeometry/ProjectiveSpectrum/BaseChange.lean`, by the affine pushout squares
      `Proj.isPushout_away`, mathlib's `Proj.map`, `awayι_comp_map` and
      `IsOpenImmersion.isPullback`), and over a field `Proj.pullbackOverIso :
      X_L ≅ Proj (L ⊗[K] S)` as schemes over `L`. The domain property avoids Laurent polynomials:
      a graded ring with a non-zero-divisor `t` of degree `1` whose `B_(t)` is a domain is a domain
      (`HomogeneousLocalization.isDomain_of_isDomain_away`, homogeneous elements suffice by
      `Ideal.IsHomogeneous.isPrime_iff`), and `(L ⊗ S)_(1 ⊗ f) ≅ L ⊗ S_(f)` is a domain since
      `D₊(f)` is geometrically integral (`Proj.isDomain_tensorProduct`,
      `Over.isDomain_tensorProduct_of_iso_proj`); generation in degree `1` is
      `Proj.adjoin_baseChange_eq_top`.
    - *Final theorems*: `Over.exists_isAlbaneseHom_of_point_of_iso_proj`,
      `Over.exists_isAlbaneseCocycle_of_iso_proj`, `Over.exists_isAlbaneseTorsor_of_iso_proj` now
      hold over any field in every characteristic (moved from `RegularForms.lean` to
      `AlbaneseCharP.lean`, `[CharZero k]` dropped; proved by base change to `K̄` and
      `Over.exists_isAlbaneseHom_pullback_of_iso_proj`). The stage-17 chart base change
      `Proj.finiteDimensional_regularForms_pullback` (B5c) stays, but is no longer used by them.
    - *C6 to `kˢ`*: `IsAlbaneseCocycle.pullback_of_iso_proj` (any Galois `Ω/K`, any `K`).
    - *C7a*: `IsAlbaneseCocycle.pullback_of_forall_exists` (see C7).
    - Review nits of stage 37: the instance `GeometricallyIntegral.comp_isIso` moved to
      `Geometrically/Integral.lean`, the surjectivity of the absolute Frobenius to `Frobenius.lean`,
      `HeightOneQuotient.frobeniusLift_bijective` to `FrobeniusQuotient.lean`;
      `Scheme.Hom.injective_of_surjective_of_injective_comp` and
      `Scheme.Hom.surjective_of_surjective_comp` are removed (mathlib has `Surjective.of_comp`);
      the proof of `InvariantDifferential.injective_pullbackAt_of_isIsogenyMaximal` is split
      (`InvariantDerivation.specFrobenius`, `frobeniusTop`, the twisted Frobenius `fromTwist` with
      `fromTwist_bijective` and `isMonHom_fromTwist`, `bijective_toHeightOneQuotientTop`).

39. **Base change along purely inseparable extensions (§7B, C7b–C7e) (done, ~1900 lines).**
    - *C7b*: spreading out along any directed family of subfields
      (`IntermediateField.isLimitSpecCone`, `Over.exists_isCocycle_of_directed`), in particular
      finite subextensions of an algebraic extension (`FiniteIntermediateField`,
      `Over.exists_isCocycle_of_isAlgebraic`).
    - *C7c*: the Weil restriction of schemes (`RingTheory/WeilRestriction.lean`,
      `AlgebraicGeometry/WeilRestriction.lean`): functor of points, Zariski sheaf, affine charts,
      representability by `Scheme.LocalRepresentability`, universal property over `Spec K`,
      group structure, separated, locally of finite type, quasi-compact along purely
      inseparable extensions; see C7c.
    - *C7d*: `Group/Generated.lean` for commutative separated group schemes of finite type
      (`generated.isAbelianVariety_of_universallyClosed`, `Over.exists_comp_eq_of_isCocycle`),
      with Krull dimension bounds for non-integral schemes in `Dimension.lean`.
    - *C7e*: `IsAlbaneseCocycle.pullback_of_isPurelyInseparable`,
      `IsAlbaneseCocycle.pullback_of_normal_of_iso_proj`, `Proj.isProper_toSpec`.
    - Review nits of stage 38: `Proj.toSpec`/`Proj.over` take graded algebras over any ring and
      replace `Proj.toSpecBase`; the base-change grading is
      `GradedAlgebra.baseChangeGrading 𝒜 S` (not a local notation).

40. **Base change of the Albanese morphism and torsor to `k̄` over any field (§7B, C6 (P3), C7)
    (done, ~150 lines).** For `X ≅ Proj S` over any field `K` (`S` generated in degree `1`) and
    every normal `Ω/K`, in particular `K̄`: the base change of the Albanese morphism with a
    rational point (`IsAlbaneseCocycle.isAlbaneseHom_pullback_of_normal_of_iso_proj`) and of the
    Albanese torsor (`IsAlbaneseCocycle.isAlbaneseTorsor_pullback_of_normal_of_iso_proj`) are the
    Albanese morphism and torsor of `X_Ω`, and for an algebraic closure `Ω` moreover
    `P_Ω ≅ A_Ω` as torsors, turning `α_Ω` into an Albanese morphism
    (`IsAlbaneseCocycle.isAlbaneseTorsor_pullback_of_isAlgClosure_of_iso_proj`); examples in
    `AlbanesePurelyInseparableExamples.lean`. Formal from C6/C7 (stage 39) and P3 (stage 28).
    - `Over.isProper_of_iso_proj`: `X ≅ Proj S` is proper over `K`; hence
      `IsAlbaneseCocycle.pullback_of_iso_proj` and `pullback_of_normal_of_iso_proj` no longer
      assume `LocallyOfFiniteType X.hom` and `QuasiCompact X.hom`, and
      `pullback_of_isPurelyInseparable` no longer assumes `Algebra.IsAlgebraic K Ω` (implied by
      `IsPurelyInseparable K Ω`).
    - `Group/Generated.lean`: the hypotheses `IsSeparated`, `LocallyOfFiniteType`,
      `QuasiCompact` and `IsCommMonObj` on `B` are introduced in the section constructing
      `generated` only where used, and the abelian-variety part assumes only
      `IsAbelianVariety B`; no `omit` is left.
    - The module docstring of `AlgebraicGeometry/WeilRestriction.lean` no longer claims the
      purely inseparable variant (only single points in affine opens), which is not formalised.

Next: see "What is left for the whole Albanese project" at the end of §7B (base change for `X`
with only `X_{k̄}` projective over imperfect `k`, proper non-projective `X` through Chow's lemma,
and T for rational maps and arbitrary varieties), with size estimates and plans.

Over any field `k`, in every characteristic, for `X` projective over `k` (stage 38) or with
`X_{k̄}` projective (stage 37), TB1 (with a rational point), TB2-diff (the Albanese variety and
the universal difference morphism without a rational point) and TB2 (the Albanese torsor `Alb¹(X)`
with its universal property, by Galois descent, C4) are proved:
`Over.exists_isAlbaneseHom_of_point_of_iso_proj`, `Over.exists_isAlbaneseCocycle_of_iso_proj`,
`Over.exists_isAlbaneseTorsor_of_iso_proj`. Their compatibility with base change (C6) is proved
to finite Galois extensions, to every Galois extension (e.g. `kˢ`) for `X` projective over `k`
(stage 38), to `k̄` for perfect `k`, and since stage 39 to `k̄` (any normal extension) over any
field, through the purely inseparable base change `k̄/kˢ` (§7B, C7), together with the Albanese
morphism and torsor (stage 40).

## 6. Open points to settle with the original text

- Exact statement and numbering of Serre's existence theorem and of the dimension-bound lemma
  in E10 §3, and whether Serre's bound is via differentials (route D) or via the Picard variety
  of the earlier exposés of the seminar (route P). The plan above is written so that L8 is a
  single replaceable node.
- How Serre controls the isogeny degree in L10 in characteristic `p`. Settled: Serre's Th. 1
  (exposé 10) uses the ascending chain of function fields inside `R(V²ⁿ)` and Lemme 1
  (subextensions of finitely generated extensions are finitely generated), i.e. the same
  function-field argument as L10 (staging, every characteristic).
- Whether T needs full Weil extension (L6b) at all, or only L6a (see under L6).
- Whether Serre states T for arbitrary varieties (rational maps) or for normal/complete ones;
  with L0 and L6 the rational-map version for arbitrary varieties follows from the smooth case.

---

## 7. Beyond algebraically closed fields of characteristic 0

The existence theorem in the staging library is `Over.exists_isAlbaneseHom_of_iso_proj`: an
Albanese morphism for projective, geometrically integral `X` over an algebraically closed field
of characteristic 0. This section plans the two generalisations: (A) positive characteristic over
an algebraically closed field, and (B) base fields that are not algebraically closed. Both need new
mathematics, not just weaker hypotheses.

**References for this section.** Numéros 1–3 of Serre's exposé 10 (pages 10-01 to 10-09 of the
Numdam scan) were read for this section, from the page images rather than the OCR. The statements
cited as *Déf. 2* (p. 10-02), *Th. 1* and *Lemme 1* (pp. 10-02, 10-03), *Th. 2* (p. 10-04),
*Th. 3* (p. 10-07), *Cor. to Th. 3* (p. 10-08), *Th. 4*, *Lemme 5* and *Rem. 1, 2* below are those
of exposé 10. Exposé 10 has no Proposition 3. The other references (Lang, Milne, Schröer) were not
checked line by line.

### 7.0 Where the current hypotheses are used

*Characteristic 0* (`CharZero k`) enters in exactly four places:

| use | declaration | why char 0 | in char `p` |
|---|---|---|---|
| pullback of function-field differentials along dominant maps is injective | `Scheme.Hom.functionField_kaehlerMap_injective` (`AlgebraicGeometry/Kaehler.lean`) | `k(X)/k(Y)` is finitely generated, hence separably generated, hence formally smooth | false: Frobenius `X ⟶ X⁽ᵖ⁾` kills `Ω` |
| generating morphisms pull back invariant differentials injectively, so `dim B = dim_k V(g)` (stage 12) | `InvariantDifferential.injective_pullbackAt_of_isGenerating`, `finrank_pullbackSpan_of_isGenerating`, `topologicalKrullDim_le_finrank_regularForms` | the item above, applied along the dominant `sumDiffHom g N` | false: Frobenius `F : A ⟶ A⁽ᵖ⁾` and Verschiebung (on a supersingular elliptic curve) generate but pull back every invariant form to `0`. **Replaced** (stage 37): isogeny-maximal `γ` out of `X` satisfying Serre's condition pull back injectively (`InvariantDifferential.injective_pullbackAt_of_isIsogenyMaximal`, A1–A4), applied to the normalization (A8) |
| `k(X)` separable over `k(u)` for the graded Noether normalization `u` (stages 13, 14) | was `Proj.finiteDimensional_regularForms` (`Algebra.IsSeparable.of_integral`) | every algebraic extension is separable | **removed** (stage 30): a *separable* graded Noether normalization (A5) gives `Proj.finiteDimensional_regularForms` with `[PerfectField k] [Infinite k]`. `Over.exists_isAlbaneseHom_of_charts` and the base change `Proj.finiteDimensional_regularForms_pullback` still take `[CharZero k]` |
| `Ω[K⁄k] = 0` for `K` finite over `k` (the case `dim X = 0` of the same proof) | `Over.finiteDimensional_regularForms_of_finiteDimensional` | `K/k` separable | **removed** (stage 30): `[PerfectField k]` (A6) |

The dimension bound of L8 *itself* is not where characteristic `p` fails: the bound
`dim B ≤ dim_k Ω¹_reg(X)` still holds for normal `X` (Serre, Cor. to Th. 3). Only its proof via
"every generating `g` pulls back invariant forms injectively" fails. The degree bounds of L10
(`Scheme.Hom.exists_degree_le`, `Over.exists_degree_le_of_forall_topologicalKrullDim_le`) and
`IsAbelianVariety.isIso_of_degree_eq_one` (degrees count inseparable degree too) do not use the
characteristic. Graded Noether normalization needs `Infinite k` only
(`GradedAlgebra.exists_algebraicIndependent_isIntegral` has no `IsAlgClosed`);
`Proj.exists_chartData` takes `Infinite k` only; `Proj.exists_chartData_isSeparable` (stage 30)
takes `[Infinite k] [PerfectField k]`. So after stage 30 characteristic 0 enters the projective
case only through the second row (the injectivity of `g^*`), which A3 isolates as the hypothesis
`hinj`. Since stage 37 `hinj` holds for the normalization of `X` in characteristic `p` (A4, A8), so
TB1 for projective `X` over `k̄` holds in every characteristic, and since stage 38 (B5b) for
`X ≅ Proj S` over any field.

*Algebraic closedness* (`IsAlgClosed k`) is used for the items below. Since stage 16, L5, I4 and
T₀ also hold over any field (with an explicit rational point for T₀), by base change to `k̄`
(§7B); the statements over `k̄` remain the input.
- L3 (`Γ(X, 𝒪_X) = k`, via `IsAlgClosed.ringHom_bijective_of_isIntegral`);
- L4 and L5 (rigidity, and morphisms of abelian varieties are translated homomorphisms), through
  `k`-points (closed points are `k`-points: `pointEquivClosedPoint`);
- I4 (`IsAbelianVariety.isIso_of_degree_eq_one`: translates of an open by `k`-points cover);
- D6 (invariant differentials are defined as invariant under translations by `k`-points, and the
  translations act transitively on closed points);
- T₀ (`Over.exists_isAlbaneseHom`: a base point `x₀ : X(k)`, which exists by the Nullstellensatz);
- the definition of `IsAlbaneseHom` itself, which is only the right notion with a `k`-point.
  Without one, `IsAlbaneseCocycle` (stage 18) is the replacement (§7B, TB2-diff).

### 7A. Positive characteristic, `k` algebraically closed

**Serre's argument** (exposé 10, numéros 1–3). Serre calls a generating `f : V ⟶ A` *maximal*
(resp. *radiciellement maximal*) if every factorisation `f = g ≫ h` with `h` an isogeny (resp. a
purely inseparable isogeny) has `h` an isomorphism (Déf. 2). Every generating `f` factors as a
maximal morphism followed by an isogeny (Th. 1). The proof uses the strictly increasing chain of the
function fields `R(Aᵢ)` inside `R(V²ⁿ)` and the fact that subextensions of finitely generated
field extensions are finitely generated (Lemme 1). A universal morphism is a maximal one with
`dim A` maximal (Th. 2).

The criterion for the dimension bound is Th. 3 (p. 10-07):

> *Théorème 3. Soit V une variété, A un groupe algébrique commutatif, f : V → A un morphisme. Si
> f\* : s_A → D(V) est injectif, f est radiciellement maximal. Inversement, si f est
> radiciellement maximal, et si V est normale, f\* est injectif (cf. [5]).*

Here `f` is not assumed to be generating, and `A` need not be an abelian variety. Hence (Cor. to
Th. 3, p. 10-08) `dim A ≤ dim Ω(V)` for normal `V` and *every* generating `f`: apply Th. 3 to the
maximal factor of Th. 1, which has the same dimension. Serre's `Ω(V)` is the space of forms
regular at every *simple* point of `V`, which can be larger than `Over.regularForms` (forms
regular at every point). For the bound the smaller space is enough: `g` is a morphism, so
`g^*ω` is regular at every point of `X` for every invariant form `ω`, and the image of `g^*`
already lies in `Over.regularForms X`. Serre proves finiteness of `Ω(V)` by another route (Th. 4:
normalize, remove the singular locus, which has codimension `≥ 2`, then Lemme 5 via coherent
sheaves); the staging library proves finiteness of `Over.regularForms` for projective `X` by the
chart argument of stages 13–14 instead.

The converse in characteristic `p` (b-2) goes as follows, in Serre's notation. Let `n* ⊆ s_A` be
the kernel of `f^*` on invariant forms. Since `C f^* = f^* C` for the Cartier operator `C`, `n*`
is stable under `C`. Since `⟨X^p, ω⟩ = ⟨X, Cω⟩^p` (Lemme 4), the orthogonal `n ⊆ t_A` of `n*` in
the Lie algebra is a `p`-Lie subalgebra. The theory of height-one purely inseparable isogenies
(exposé 6) gives `h : A ⟶ B` of height one with kernel `n` on tangent spaces. Then `h ∘ f` has
zero tangent map, so it factors through `V ⟶ B^{1/p}`, which is a morphism by Zariski's main
theorem (`V` normal). Since `h` has height one, `B^{1/p} ⟶ B` factors through `A`, and radicial
maximality shows that `B^{1/p} ⟶ A` is an isomorphism, so `n = t_A` and `n* = 0`.

Rem. 1: normality can be weakened to `R(V)^p ∩ 𝒪_P = 𝒪_P^p` for all `P`. Rem. 2: `f^*` is
injective if and only if `f_n : V²ⁿ ⟶ A` is separable for large `n`. So "reducing to separable
generating morphisms" is exactly Serre's route.

**Alternatives considered.**
- *Factor through Frobenius twists only.* This handles the case `n = s_A`, where the tangent map
  of `f` vanishes and `f` factors through `V ⟶ V⁽ᵖ⁾`. It does not handle a partial kernel `n`;
  that needs the height-one quotient `A ⟶ B`. So it does not avoid A4c.
- *Tangent space of `Pic⁰`, or `H¹(X, 𝒪_X)`* (route P, as in treatments via the dual abelian
  variety; not checked against Lang or Milne). This needs the Picard scheme and coherent cohomology.
  Mathlib has neither (§1, D7). It is much larger.
- *`ℓ`-adic `H¹`.* This needs étale cohomology of varieties. Not available.

**Decision.** Follow Serre. The isogeny-maximal factorisation and the assembly (A1–A3) are formal
on top of stages 9–12 and are done (stage 15). The separable Noether normalization (A5), the
perfect-field case of `Ω[K⁄k] = 0` (A6) and the passage to the normalization (A7) are done
(stage 30). The genuinely new input was A4 (Th. 3, b-2), done in stages 31–37; A8 assembles TB1
and TB2 in characteristic `p` (stage 37).

Nodes (statement — reference — dependencies — status — size of the missing part):

- **A1. Isogeny-maximal morphisms.** `γ : X ⟶ C` is generating, and every `γ = γ' ≫ q` with `γ'`
  generating, `q` a dominant homomorphism and `dim C' ≤ dim C` has `q` an isomorphism. — Déf. 2
  ("maximal"). — D6, L7c. — **staging** (stage 15): `Over.IsIsogenyMaximal`, over any field. Serre's
  definition uses affine homomorphisms (translated homomorphisms) `q`; `Over.IsIsogenyMaximal` uses
  homomorphisms. Over an algebraically closed field the two agree, because a translation by
  `t ∈ C(k)` lifts along the surjective `q` to some `t' ∈ C'(k)`. Over a non-closed field `t` need
  not lift, so there the definition is the pointed one; for TB1, where everything is pointed at
  `x₀`, this is the right notion. Requiring `γ'` to be generating adds nothing: the abelian variety
  generated by `γ'` maps onto `C`, so its dimension is at least `dim C ≥ dim C'`.
- **A2. Maximal factorisation.** Every generating `α : X ⟶ A` is `γ ≫ q` with `γ` isogeny-maximal
  and `q` an isogeny (`dim C = dim A`). The degrees of such `q` are bounded *without* a dimension
  bound (generated index `≤ dim C ≤ dim A`), so take `deg q` maximal and use multiplicativity and
  I4. — Th. 1. — L10, I4. — **staging** (stage 15): `Over.exists_degree_le_of_isGenerating` (any
  field), `Over.IsGenerating.exists_isIsogenyMaximal` (algebraically closed field, any
  characteristic).
- **A3. Assembly modulo Th. 3.** If `Ω¹_reg(X)` is finite-dimensional and isogeny-maximal
  generating morphisms pull back invariant forms injectively, then `X` has an Albanese morphism,
  in every characteristic. — Cor. to Th. 3. — A2, D8. — **staging** (stage 15):
  `Over.exists_isAlbaneseHom_of_finiteDimensional_regularForms_of_injective`, with the
  characteristic-free `InvariantDifferential.finrank_pullbackSpan_of_injective` and
  `InvariantDifferential.topologicalKrullDim_le_finrank_regularForms_of_injective`. With A5 and A6
  (stage 30): `Over.exists_isAlbaneseHom_of_iso_proj_of_injective` (`X ≅ Proj S` over `k = k̄` of
  any characteristic, hypothesis `hinj` for isogeny-maximal `γ : X ⟶ C`); with A7 (stage 30):
  `Over.exists_isAlbaneseHom_of_iso_proj_of_injective_normalization` (hypothesis `hinj` for
  isogeny-maximal `γ : X^ν ⟶ C` out of the normalization, plus the instance
  `LocallyOfFiniteType (Over.normalization X).hom`, which
  `Over.locallyOfFiniteType_normalization_of_iso_proj` provides; stage 31:
  `Over.exists_isAlbaneseHom_of_iso_proj_of_injective_normalization'` without that instance).
  The hypothesis `hinj` for `X^ν` is A4 for `X^ν`; it is discharged in stage 37 (A8).
- **A4. Th. 3, b-2.** `X` normal (or Rem. 1), `γ` radiciellement maximal (isogeny-maximal suffices,
  since maximal implies radiciellement maximal): then `γ^*` is injective on invariant forms. This
  discharges the hypothesis `hinj` of A3 / A7 directly. — Th. 3, exposé 6. — A4a–A4f. —
  **staging** (A4e, A4a: stage 31; A4b: stage 32; A4c-1: stage 33; A4c-2: stages 34–36; A4d,
  A4f and the generalization of A4b to non-dominant `γ`: stage 37). The theorem (file
  `AlgebraicGeometry/AlgClosed/SerreCriterion.lean`):
  `InvariantDifferential.injective_pullbackAt_of_isIsogenyMaximal p (hγ : Over.IsIsogenyMaximal γ)
  (hX : Over.IsPowClosed X p) : Function.Injective (pullbackAt γ (genericPoint X.left))`
  for `X` geometrically integral of finite type over `k = k̄` of characteristic `p` and
  `γ : X ⟶ C` to an abelian variety; the hypothesis `Over.IsPowClosed X p` is Serre's Rem. 1
  (`R(V)^p ∩ 𝒪_P = 𝒪_P^p`, on nonempty affine opens: a rational function whose `p`-th power is a
  section is a section), in the form proved for `X^ν` by A4e. Sub-nodes:
  - **A4e. Rem. 1 for the normalization.** For `X^ν`, `Γ(X^ν, U)` is integrally closed in
    `k(X)` for every nonempty affine open `U` (so `hX` holds: `t` is a root of `T^p - t^p`). —
    **staging** (stage 31, ~130 lines in the mirror `AlgebraicGeometry/Normalization.lean`;
    estimate was 150–300). The route is through stalks rather than basic opens: the sections of
    `X^ν` over `ν⁻¹ V` are the integral closure of `Γ(X, V)` in the field `Γ(Spec k(X), ⊤)`
    (`Scheme.Hom.normalizationObjIso`), hence integrally closed
    (`Scheme.Hom.isIntegrallyClosed_normalization_preimage`); so the stalks of `X^ν` are
    integrally closed (`Scheme.isIntegrallyClosed_stalk_normalization`), and a domain is
    integrally closed if its localizations at maximal ideals are
    (`IsAffineOpen.isIntegrallyClosed_of_isIntegrallyClosed_stalk`,
    `Scheme.isIntegrallyClosed_normalization_of_isAffineOpen`). The form of `hX` proved:
    `Scheme.exists_germToFunctionField_normalization_eq_of_pow` (`t ^ n` a section, `n ≠ 0`,
    implies `t` a section). The Lean target of A4 should take `hX` in this form, or better the
    hypothesis `∀ U, IsAffineOpen U → Nonempty U → IsIntegrallyClosed Γ(X, U)`.
  - **A4a. Lie algebra and `p`-operation.** `t_A` = translation-invariant derivations of `k(A)`
    (dual to `s_A`, D6), commutative (Lemme 2), stable under `X ↦ X^p`, which is semilinear. —
    **staging** (stage 31, ~590 lines; estimate was 500–800): the new mirror
    `RingTheory/Derivation/Basic.lean` (`Derivation.iterate_map_mul`,
    `Derivation.iterateExpChar`, `Derivation.iterateExpChar_smul`,
    `Derivation.iterateExpChar_add`, `ExpChar.sum_antidiagonal_choose_nsmul`) and the new file
    `AlgebraicGeometry/Group/InvariantDerivation.lean`: `InvariantDerivation.invariant G`
    (a `LieSubalgebra k (Derivation k K K)`), `Over.kaehlerStalkPairing` (derivations of a stalk
    as functionals on its differentials) with `Over.forall_derivation_stalkMap_iff`
    (`Δ ∘ φ^* = φ^* ∘ D` iff `⟨Δ, φ^* ω⟩ = φ^* ⟨D, ω⟩`), `mem_invariant_iff`,
    `exists_algebraMap_eq_kaehlerStalkPairing` (the pairing of invariant derivations and
    invariant differentials is constant), `pairing`, `pairingEquiv` (perfect duality
    `t_G ≃ₗ[k] Module.Dual k s_G`), `finrank_invariant`, `lie_eq_zero` and `IsLieAbelian`
    (Lemme 2), `iterateExpChar_mem`, `pMap : t_G →ₛₗ[frobenius k p] t_G`. Lemme 2 is proved with
    derivations of `k(G × G)` acting on one factor (`prodDerivation`, `prodDerivation_fst`,
    `prodDerivation_snd`, `prodDerivation_mul`, from the additivity `pullbackAt_mul`), so
    neither `Ω²` nor triple products are needed. For A4b: the pairing is
    `Over.kaehlerStalkPairing` restricted to `t_G × s_G`, and `exists_eq_sum_invariantBasis`
    (invariant differentials are the `k`-combinations of `invariantBasis G`).
  - **A4b. Kernel stable under the Cartier operator.** `n* = ker(γ^* : s_A → Ω[k(X)⁄k])` gives a
    `p`-Lie subalgebra `n = (n*)^⊥ ⊆ t_A`. — **staging** (stage 32, ~740 lines; estimate was
    700–1100), for dominant `γ` (`γ` maps the generic point of `X` to that of `A`). In the new
    file `AlgebraicGeometry/Group/CartierKernel.lean`: the Cartier operator on invariant
    differentials `InvariantDerivation.cartier` (semilinear for the inverse Frobenius), defined as
    the transpose of the `p`-map through the perfect pairing, so that Serre's Lemme 4 is its
    defining property (`pairing_cartier_pow : ⟨D, C ω⟩^p = ⟨D^p, ω⟩`); `C` preserves `n*`
    (`pullbackAt_cartier_eq_zero`); the Lie subalgebra `n` (`pullbackOrthogonal γ`), stable under
    the `p`-map (`pMap_mem_pullbackOrthogonal`), with `n = t_A` iff `γ^*` is injective
    (`pullbackOrthogonal_eq_top_iff`, the form used in A4f). The proof tests `γ^* C ω` against all
    derivations `Δ` of `k(X)`: `Δ ∘ γ^* = ∑ cᵢ γ^* ∘ Dᵢ` with `cᵢ = ⟨Δ, γ^* ωᵢ⟩` for the basis
    `ωᵢ` of `s_A` and its dual basis `Dᵢ` of `t_A` (`apply_stalkMapOfSpecializes`), and the
    relative Hochschild formula gives `⟨Δ^p, γ^* ω⟩ = ∑ cᵢ^p ⟨Dᵢ^p, ω⟩ + Δ^{p-1} ⟨Δ, γ^* ω⟩`
    (`kaehlerStalkPairing_iterateExpChar_kaehlerStalkMap`); so `γ^* ω = 0` gives
    `⟨Δ, γ^* C ω⟩^p = ∑ cᵢ^p ⟨Dᵢ^p, ω⟩ = 0`. The commutative algebra is in the new file
    `RingTheory/Derivation/Hochschild.lean` (upstreamable): the rank one identity
    `(D + s)^p 1 = s^p + D^{p-1} s` (`Derivation.iterate_add_mul_one`, by a test-ring argument on
    `A[X]` with the derivation `D + s ∂/∂X`, where `D^p` being a derivation kills the middle
    coefficients of the symbol of `(D + s ∂/∂X)^p`), the coefficientwise derivation of
    `MvPolynomial` (`Derivation.mvPolynomialMapCoeffs`), and Hochschild's formula for
    `Δ = ∑ cᵢ Dᵢ` with pairwise commuting `Dᵢ`, relative to a ring homomorphism
    (`Derivation.iterate_apply_ringHom_eq`; the symbol of `Δ^m` in `B[ξ]` is `(δ + ∑ cᵢ ξᵢ)^m 1`
    for the coefficientwise `δ`, so the rank one identity applies), with the absolute forms
    `Derivation.iterateExpChar_sum_smul` and `Derivation.iterateExpChar_smul_self`.
    **No `p`-bases are needed, and the planned `p`-basis lemma is false**:
    `ker(Ω[F⁄k] ⊗ K → Ω[K⁄k])` need not be spanned by `d(F ∩ K^p)`. Example: `k` perfect,
    `F = k(s, t) ⊆ K = k(s, z, w)` with `t = z^p + w^p s`. Then `dt - w^p ds` lies in the kernel,
    but `F ∩ K^p = F^p`: for `f ∈ F`, `df = f_s ds + f_t dt` maps to `(f_s + w^p f_t) ds`, which
    vanishes only if `f_t = 0` (else `w^p ∈ F`, so `F ⊇ k(s, z^p, w^p)` has transcendence degree
    3), so `d(F ∩ K^p) = 0`. The planned file `RingTheory/Kaehler/PBasis.lean` is dropped.
    *Non-dominant `γ`* (stage 37): `pullbackAt_cartier_eq_zero` and
    `pMap_mem_pullbackOrthogonal` hold for every `γ` from an integral scheme. The computation
    takes place in the stalk `𝒪_{A,γ(ξ)}` at the image of the generic point instead of `k(A)`:
    invariant derivations are regular at every point (`InvariantDerivation.isRegularAt`, new file
    `AlgebraicGeometry/Group/InvariantDerivationRegular.lean`: the regular locus contains a
    nonempty open, by the finite generation of `Γ(A, U)`, is translation-stable and stable under
    generization, hence everything), so they restrict to derivations `Dᵢ_x` of the stalks
    (`restrictStalk`), and the values of the invariant differentials form a basis of
    `Ω[𝒪_{A,x}⁄k]` (`sum_kaehlerStalkPairing_restrictStalk_smul_valueAt`). The reduction of
    A4f to the dominant `sumDiffHom γ N` (which would have needed `X^N × X^N` integral and
    injectivity of `Ω[𝒪_{Y,y}⁄k] → Ω[k(Y)⁄k]` on the non-smooth `X^N × X^N`) is not needed.
  - **A4c. Height-one isogenies from `p`-Lie subalgebras.** Jacobson's correspondence between
    intermediate fields `K^p k ⊆ E ⊆ K` and restricted Lie subalgebras of `Der_k(K)` that are
    `K`-subspaces, with `K = k(A)`. Translation-invariant `E` give `B` = the normalization of `A` in
    `E`, with a group structure and the height-one isogeny `A ⟶ B`. The group law on `B` is itself
    real work: the multiplication `B × B ⟶ B` comes from `E ⊗ E`, and one has to show that it
    extends from the generic point to a morphism. Two stages:
    - **A4c-1. Jacobson's correspondence.** Pure field theory, upstreamable. — **staging**
      (stage 33, ~640 lines in the new file `FieldTheory/PurelyInseparable/Jacobson.lean`;
      estimate was 2000–3500): for `K` of characteristic `p`, `k ⊆ K`, intermediate fields `E`
      with `K^p ⊆ E` and `[K : E]` finite, and finite-dimensional restricted `𝔤 ⊆ Der_k(K)`
      (`Derivation.IsRestrictedLieSubmodule p 𝔤`: a `K`-subspace stable under `⁅·,·⁆` and
      `D ↦ D^p`),
      `IntermediateField.constants_derivations` (`K^{Der_E(K)} = E`, from
      `IntermediateField.exists_mem_derivations_apply_eq_one`),
      `Derivation.IsRestrictedLieSubmodule.derivations_constants` (`Der_{K^𝔤}(K) = 𝔤`),
      `Derivation.IsRestrictedLieSubmodule.finrank_constants` (`[K : K^𝔤] = p^{dim_K 𝔤}`),
      `IntermediateField.finrank_eq_pow_finrank_derivations` (`[K : E] = p^{dim_K Der_E(K)}`),
      `IntermediateField.finiteDimensional_derivations`, the order isomorphisms
      `IntermediateField.jacobsonOrderIso` and
      `IntermediateField.jacobsonOrderIsoOfFiniteDimensional` (all intermediate fields, for
      finite `K / k` with `K^p ⊆ k`), and the antitone Galois connection
      `IntermediateField.gc_derivations_constants`. No `p`-bases and no
      Jacobson–Bourbaki theorem: `Der_{K^𝔤}(K) = 𝔤` and the degree formula are proved together by
      induction on `dim_K 𝔤`. For `D₀ ∈ 𝔤` with `D₀ x = 1`, `𝔥 = {D ∈ 𝔤 | D x = 0}` is restricted
      of codimension one, `D₀` preserves `F = K^𝔥` (as `⁅D₀, 𝔥⁆ ⊆ 𝔥`), `D₀^p ∈ 𝔥` vanishes on `F`,
      and peeling off the top terms `(D₀^m y / m!) x^m` gives `F = K^𝔤⟮x⟯`, of degree `p`
      (`IntermediateField.mem_adjoin_simple_of_iterate_eq_zero`). Existence of derivations is by
      induction on `[K : E]`: `d/dX` on `E[X] / (X^p - y^p)` (`Derivation.liftOfSurjective`) if
      `K = E⟮y⟯`, else pass to `E⟮z⟯` for `z ∉ E⟮y⟯`, which does not contain `y` by comparing
      degrees. The estimate was far too high: the restrictedness hypothesis is on `𝔤` itself, so
      the non-commutative Jacobson formula for `(D + E)^p` is never needed, and the only `p`-th
      powers of `K`-linear combinations computed are those of commuting derivations, in
      `Derivation.isRestrictedLieSubmodule_span` (Hochschild's formula of A4b,
      `Derivation.iterateExpChar_sum_smul`).
    - **A4c-2. The height-one quotient.** The quotient `B` with its group law and `A ⟶ B` (new file
      `AlgebraicGeometry/Group/HeightOneQuotient.lean`). — **staging, first part** (stage 34, ~730
      lines in the new file and ~100 of general lemmas): the field `E = k(A)^n`
      (`InvariantDerivation.constantsField`) with `dim_K (K·n) = dim_k n`
      (`InvariantDerivation.finrank_functionFieldSpan`), `[K : E] = p^{dim_k n}`, `Der_E(K) = K·n`,
      translation invariance and injectivity of `n ↦ E`; the scheme `B`, glued from `Spec Γ(A, U)^n`
      over the affine opens `U` of `A`, as a quasi-coherent algebra over `A` through the Frobenius,
      over `k`, the quotient morphism, bijective on points, `B` integral, `Frac Γ(A, U)^n = E`, and
      `deg(A ⟶ B) = p^{dim_k n}`. The route is not the normalization of `A^{(p)}` in `E`: that needs
      `A` normal (mathlib has no normality of smooth or regular schemes) and Frobenius twists. —
      **staging, second part** (stage 35, ~590 net lines, mostly in the new file
      `AlgebraicGeometry/HeightOneQuotient.lean`): the construction for any integral `X` and
      subfield `E ⊇ k(X)^p` (`AlgebraicGeometry.heightOneQuotient E hE`, specialized to
      `InvariantDerivation.heightOneQuotient A n p`) and steps 1–2 below, with part of 5. —
      **staging, third part** (stage 36, ~1830 net lines; A4c-2 is complete). Steps, with
      status:
      1. *structure of `B`* — **done** (stages 35, 36): the preimage of the chart `Spec Γ(U)^n`
         under `π : A ⟶ B` is `U` (`HeightOneQuotient.isPullback`); `π` is integral, a
         homeomorphism (`HeightOneQuotient.isHomeomorph`), finite and scheme-theoretically
         dominant; `B` is of finite type over `k` (Artin–Tate,
         `HeightOneQuotient.locallyOfFiniteType_liftSpec`); `Γ(B, W) = Γ(π⁻¹ W)^n` for all opens
         `W` (`HeightOneQuotient.range_app`, `appRingEquiv`, stage 36).
      2. *universal property* — **done** (stages 35, 36): a morphism `g : X ⟶ Y` whose functions
         `g^* s` have germs in `E` factors uniquely through `π` (`HeightOneQuotient.lift`,
         `hom_ext`; since stage 36 for every `Y`, as `π` is an epimorphism), and the condition
         is necessary (`comp_app_mem_subring`); for abelian varieties `InvariantDerivation.lift`.
         Recognition of height one quotients: `HeightOneQuotient.isIso_lift` (stage 36).
      3. *products* — **done** (stage 36): `(X ×ₖ Y) / G ≅ X / E ×ₖ Y / F`
         (`HeightOneQuotient.prodIso`, in the new file
         `AlgebraicGeometry/HeightOneQuotientProduct.lean`) under a generation hypothesis on
         `U ×ₖ V`, verified for `A × A` and `G = k(A × A)^{n ⊕ n}` by flatness over `k`
         (`InvariantDerivation.mem_closure_of_mem_subring_prodConstantsField`,
         `prodHeightOneQuotientIso`). `B ×ₖ B` integral was not needed separately: it is the
         height one quotient of the integral `A ×ₖ A`.
      4. *group law* — **done** (stage 36): `μ_B` (`InvariantDerivation.mul`, `tensorHom_mul`),
         `η_B = η_A ≫ π`, `ι_B` (`quotientInv`, via `derivation_invMap`); the axioms after
         composing with products of `π`, which are epimorphisms by flat base change of
         scheme-theoretic dominance (`epi_of_isSchemeTheoreticallyDominant`); instances
         `GrpObj (heightOneQuotient A n p)` and `IsMonHom (toHeightOneQuotient n p)`.
      5. *abelian variety and kernel* — **done** (stages 35, 36): separated and proper
         (`HeightOneQuotient.isSeparated`, `isProper`), geometrically integral
         (`HeightOneQuotient.geometricallyIntegral`, no `k = k̄` needed), smooth by mathlib's
         `smooth_of_grpObj`, so `IsAbelianVariety (heightOneQuotient A n p)`; the kernel of the
         tangent map is `n` (`pairing_pullbackAt_toHeightOneQuotient_eq_zero_iff`, stated through
         the duality `t ≅ s^*`: no linear tangent map `t_A ⟶ t_B` was needed). The rank
         statement `dim t_B = dim A` is automatic (`B` is an abelian variety of dimension
         `dim A`, `π` being finite and surjective) but not formalized.
      For A4d: the quotient by `n = t_A` has function field `k(A)^p · k`; more generally, for
      any integral `X` the quotient `X ⟶ X / (k(X)^p · k)` with its universal property (for
      every target since stage 36) may replace the Frobenius twist `X^{(p)}` there.

    *mathlib:* `Scheme.Normalization` (`AlgebraicGeometry/Normalization.lean`; stage 30 adds the
    normalization of an integral scheme in its function field and its birationality), no Jacobson
    correspondence (now in staging, A4c-1), no quotients by finite group schemes.
  - **A4d. Zero tangent map factors through Frobenius.** If `φ : X ⟶ B` pulls back all
    invariant differentials of the abelian variety `B` to `0`, then `φ` factors through the
    Frobenius quotient `X ⟶ X / E`, `E = k(X)^p · k`, and under `hX` the latter is the Frobenius
    twist. — **staging** (stage 37, ~420 lines; estimate was 300–600). New file
    `AlgebraicGeometry/Frobenius.lean`: the absolute Frobenius `Scheme.frobenius` (identity on
    points, `f ↦ f^p` on sections), natural (`Scheme.Hom.comp_frobenius`), `Spec` of the
    Frobenius on affine schemes (`Scheme.frobenius_Spec`). New file
    `AlgebraicGeometry/FrobeniusQuotient.lean`: `Over.frobeniusField X` (the functions killed by
    all `k`-derivations), the height one quotient `Over.frobeniusQuotient X p` over `k` with its
    universal property `Over.frobeniusQuotientLift`; the factorization of the Frobenius through
    every height one quotient (`HeightOneQuotient.frobeniusLift`, over the Frobenius of the base:
    `frobeniusLift_comp`), `Over.fromFrobeniusQuotient` over the Frobenius of `Spec k`
    (`fromFrobeniusQuotient_hom`), and `Over.isIso_fromFrobeniusQuotient`: under Serre's
    condition `Over.IsPowClosed X p` and for perfect `k`, `X / E ≅ X` (by
    `HeightOneQuotient.isIso_lift`). The field theory: functions with vanishing differential over
    a perfect field are `p`-th powers
    (`IntermediateField.exists_pow_eq_of_forall_derivation_apply_eq_zero`, from Jacobson's
    `constants_derivations` and `IntermediateField.finiteDimensional_of_forall_pow_mem` for `K`
    essentially of finite type). The factorization criterion itself is
    `InvariantDerivation.app_mem_subring_frobeniusField` (in `SerreCriterion.lean`): by the
    regularity of invariant derivations, `Δ ∘ φ^* = ∑ᵢ ⟨Δ, φ^* ωᵢ⟩ φ^* ∘ Dᵢ` on the stalk of `B`
    at `φ(ξ)`, which vanishes. No Frobenius twists `X⁽ᵖ⁾` of schemes and no Zariski main theorem
    are needed: the twist is replaced by the quotient `X / E`, which under `hX` is `X` itself
    with the structure morphism composed with the Frobenius of `Spec k`.
  - **A4f. Assembly of Th. 3, b-2.** — **staging** (stage 37, ~340 lines in
    `AlgebraicGeometry/AlgClosed/SerreCriterion.lean`; estimate was 400–800). For
    `n = (ker γ^*)^⊥` (restricted by A4b for any `γ`), `B = C / n` and `C' = C / t_C`:
    `π_B^* ω` is invariant for `ω ∈ s_B` (`pullbackAt_genericPoint_mem_invariant`) and orthogonal
    to `n`, hence in `ker γ^*` (`pullbackAt_eq_zero_of_forall_pairing_eq_zero`, double
    annihilator), so `X ⟶ C ⟶ B` kills `s_B` (`pullbackAt_comp_toHeightOneQuotient_eq_zero`) and
    factors through `X / E ≅ X` (A4d). `C ⟶ C'` factors through `B`
    (`toHeightOneQuotientTop`, since `k(C)^{t_C} ⊆ k(C)^n`), and the Frobenius of `C` factors
    through `C'` (`frobeniusLift`). Twisting `B` by the Frobenius of `Spec k`
    (`(Over.map e).obj B`, the same scheme with structure morphism composed with
    `e = Spec.map (frobenius k p)`, an abelian variety by `isAbelianVariety_map`, with the group
    law transported along the product-preserving equivalence `Over.map e`) makes
    `B ⟶ C' ⟶ C` a morphism `q'' : B^{(1/p)} ⟶ C` over `k`, a homomorphism by rigidity
    (`IsAbelianVariety.isMonHom_of_one_comp`), bijective on points, through which `γ` factors.
    So `B^{(1/p)} ⟶ C` generates and has dimension `dim C`; isogeny-maximality makes `q''` an
    isomorphism, so `deg (B ⟶ C') = 1` and `p ^ dim C = p ^ dim n`
    (`eq_top_of_degree_eq_one`), i.e. `n = t_C` and `γ^*` is injective
    (`pullbackOrthogonal_eq_top_iff`).
- **A5. Separable graded Noether normalization.** For `k` infinite and perfect and `S` a graded
  domain generated in degree `1`, there are linear forms `y₀, …, y_d` with `S` integral over
  `k[y]` and `Frac S_(y₀)` separable over `k(y₁/y₀, …, y_d/y₀)`. — classical. —
  `RingTheory/GradedAlgebra/NoetherNormalization.lean`. — **staging** (stage 30, ~330 lines in
  the new file `RingTheory/GradedAlgebra/SeparableNoetherNormalization.lean` and ~150 in
  `ProjectiveSpectrum/RegularForms.lean`; estimate was 600–1200):
  `GradedAlgebra.exists_algebraicIndependent_forall_isIntegral_isSeparable`, which gives the
  separability for *every* nonzero `f` of degree `1` at once (`xᵢ / f` separable over
  `k(y / f)` in any field containing `S_(f)`), hence for all standard charts `D₊(yᵢ)`. The route is
  not the determinant argument sketched before but the inductive choice of
  `GradedAlgebra.exists_algebraicIndependent_forall_isIntegral`, made separable: a homogeneous
  relation `F` of minimal degree has some `(∂ᵢF)(x) ≠ 0` over a perfect field
  (`MvPolynomial.exists_aeval_pderiv_ne_zero`, from mathlib's
  `MvPolynomial.exists_mem_support_not_dvd_of_forall_totalDegree_le`), and for a projection
  point `c` with `F(c) ≠ 0`, `c_j = 1` and `∑ cᵢ (∂ᵢF)(x) ≠ 0`
  (`MvPolynomial.exists_eval_ne_zero_and_sum_smul_ne_zero`), `x_j` is a simple root of
  `F(x - c x_j + c T)` (`MvPolynomial.derivative_aeval`, `IsSeparable.of_aeval_derivative_ne_zero`).
  Wired in: `Proj.exists_chartData_of_isIntegral` (chart data for a given Noether normalization,
  with the chart `D₊(y₀)` explicit), `Proj.exists_chartData_isSeparable`,
  `Proj.finiteDimensional_regularForms` and `Over.finiteDimensional_regularForms_of_iso_proj` with
  `[PerfectField k] [Infinite k]` in place of `[CharZero k]`.
- **A6. `Ω[K⁄k] = 0` for finite `K/k` over perfect `k`.** — mathlib
  (`Algebra.FormallyUnramified.of_isSeparable`, `PerfectField` gives separability). — **staging**
  (stage 30, a few lines): `Over.finiteDimensional_regularForms_of_finiteDimensional` takes
  `[PerfectField k]`.
- **A7. Normality.** A4 needs `X` normal, but `Proj S` with `S` a graded domain need not be.
  Replace `X` by its normalization `ν : X^ν ⟶ X` in its function field. — **staging** (stage 30,
  ~850 lines in the new file `AlgebraicGeometry/ProjectiveSpectrum/Normalization.lean`, its
  examples and the new mirror `AlgebraicGeometry/Normalization.lean`; estimate was 200–500).
  Done:
  - *transfer of the bound* (A7a): for a dominant `ν : X' ⟶ X`, `ν ≫ g` generates whatever `g`
    generates (`Over.IsGenerating.comp_of_isDominant`, from `Over.range_generatedι_comp`), so
    `Over.exists_isAlbaneseHom_of_isDominant_of_injective` bounds `dim B` by `dim Ω¹_reg(X')`.
    Neither finiteness nor surjectivity of `ν` is needed, only dominance.
  - *the normalization* (A7b): `Scheme.normalization`, `Scheme.fromNormalization` (mathlib's
    relative normalization of `Spec k(X) ⟶ X`), integral, dominant and birational
    (`IsIso X.fromNormalization.functionFieldMap`); over `k`: `Over.normalization`,
    `Over.fromNormalization`, quasi-compact, and geometrically integral
    (`GeometricallyIntegral.fromSpecStalk_genericPoint`: `k(X) ⊗[k] L` is a localization of the
    domain `Γ(X, V) ⊗[k] L`, `isDomain_tensorProduct_of_isFractionRing`, then
    `GeometricallyIntegral.of_isSchemeTheoreticallyDominant` along `Spec k(X) ⟶ X^ν`).
  - *integral charts* (A7c): `Scheme.Hom.IsIntegralChart` (affine open `U` and algebraically
    independent `w` with `K` finite separable over `k(w)` and `Γ(X, U)` integral over `k[w]`);
    they pull back along integral birational morphisms (`Scheme.Hom.IsIntegralChart.comap`); their
    sections are of finite type when `w` are sections (`Scheme.Hom.IsIntegralChart.finiteType`,
    via `IsIntegralClosure.finite`: this is where the separability of A5 replaces a general
    finiteness theorem for normalizations, which mathlib only has in the separable case); covers
    by them give `LocallyOfFiniteType` (`Scheme.Hom.locallyOfFiniteType_of_isIntegralChart`); two
    of them over standard charts give finite regular forms on `X^ν`
    (`Over.finiteDimensional_regularForms_normalization`).
  - *projective varieties* (A7d): `Proj.iSup_basicOpen_eq_top_of_isIntegral` (the `D₊(yᵢ)` cover),
    `Proj.isIntegralChart_basicOpen`, `Proj.exists_isIntegralChart`,
    `Over.locallyOfFiniteType_normalization_of_iso_proj`, and the assembly
    `Over.exists_isAlbaneseHom_of_iso_proj_of_injective_normalization` (stage 31: and its
    corollary `...'` without the instance `LocallyOfFiniteType (Over.normalization X).hom`).

  Not done: normality of `X^ν` (needed only by A4, moved there as A4e, done in stage 31); `ν`
  finite as a morphism (not needed).
- **A8. Assembly in characteristic `p`.** — **staging** (stage 37, ~150 lines in the new file
  `AlgebraicGeometry/ProjectiveSpectrum/AlbaneseCharP.lean`; estimate was ~100). Final theorems:
  - `Over.isPowClosed_normalization`: `X^ν` satisfies Serre's condition (A4e).
  - **TB1 over `k = k̄` of characteristic `p`**: `Over.exists_isAlbaneseHom_of_iso_proj_of_charP`
    (`X` geometrically integral of finite type with `X ≅ Proj S`, `S` a graded domain of finite
    type generated in degree `1`; `hinj` of
    `Over.exists_isAlbaneseHom_of_iso_proj_of_injective_normalization` is Serre's criterion for
    `X^ν`), and in every characteristic `Over.exists_isAlbaneseHom_of_iso_proj_of_isAlgClosed`.
  - **Over any field `K` of characteristic `p`** with `X_{k̄} ≅ Proj S` over an algebraically
    closed `k ⊇ K`: TB1 with a `K`-point `x₀` (`Over.exists_isAlbaneseHom_of_pullback_iso_proj_of_charP`,
    `α(x₀) = 0`), TB2-diff (`Over.exists_isAlbaneseCocycle_of_pullback_iso_proj_of_charP`, no
    rational point needed) and TB2 (`Over.exists_isAlbaneseTorsor_of_pullback_iso_proj_of_charP`,
    the Albanese torsor), by the characteristic-free base change and torsor machinery of stages
    16–29.

Total for (A): ~7000–12000 lines estimated before stage 30, dominated by A4c; ~8500 done in
stages 15 and 30–37 (A1–A3 ~200, A5–A7 ~1450, A4e and A4a ~720, A4b ~740 plus ~440 for
non-dominant `γ` (the regularity of invariant derivations), A4c-1 ~640, A4c-2 ~3470, A4d ~420,
A4f ~340, A8 ~150). (A) is complete for projective `X` (over `k̄`, or over any field when `X_{k̄}`
is projective).

### 7B. Base fields that are not algebraically closed

**The right statements.** Let `k` be any field and `X` geometrically integral of finite type over
`k`.

- **TB1 (with a rational point).** If `x₀ : X(k)`, there is an abelian variety `A` over `k` and
  `α : X ⟶ A` with `α(x₀) = 0` such that every `g : X ⟶ B` to an abelian variety over `k` with
  `g(x₀) = 0` is `α ≫ φ` for a unique homomorphism `φ`. With a `k`-point this is equivalent to
  `IsAlbaneseHom α` (translated homomorphisms, translations by `B(k)`), as in L13. The proof of
  that equivalence needs L5 over `k`.
- **TB2 (without a rational point).** There is a torsor `P` under an abelian variety `A` over `k`
  and `α : X ⟶ P` such that every `g : X ⟶ T` to a torsor under an abelian variety `B` factors
  uniquely through an equivariant map of torsors `P ⟶ T` (Serre's Remark after Déf. 2: only the
  principal homogeneous space structure of `A` matters). `IsAlbaneseHom` into abelian varieties
  is the wrong notion here: for a genus one curve `X` without rational points, `Alb¹(X) = X` is a
  torsor under `Jac(X)` that is not an abelian variety. The docstring of `IsAlbaneseHom` already
  says so. — **staging** (stage 24) for projective `X` in characteristic 0, by C2, C3 and C4
  (Galois descent of the twist of `A` by the cocycle of a point over a finite Galois extension),
  and since stage 38 in every characteristic:

  ```lean
  theorem AlgebraicGeometry.Over.exists_isAlbaneseTorsor_of_iso_proj
      (X : Over (Spec (.of k))) [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom]
      [QuasiCompact X.hom] [IsDomain S] [Algebra.FiniteType k S]
      (h𝒜 : Algebra.adjoin k (𝒜 1 : Set S) = ⊤) (e : X ≅ Proj.over 𝒜) :
      ∃ (A P : Over (Spec (.of k))) (_ : GrpObj A) (_ : ModObj A P) (α : X ⟶ P),
        IsAlbaneseTorsor A α
  ```

  `IsAlbaneseTorsor A α` contains that `A` is an abelian variety, that `P` is a torsor under `A`
  (`Over.IsTorsor`: nonempty, `(a, p) ↦ (a • p, p)` an isomorphism) and the universal property.
  Over any field, the torsor step needs only an Albanese cocycle and a point over a finite Galois
  extension:

  ```lean
  theorem AlgebraicGeometry.IsAlbaneseCocycle.exists_isAlbaneseTorsor {L : Type u} [Field L]
      [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [QuasiCompact X.hom]
      (hδ : IsAlbaneseCocycle δ) (x₀ : Over.specOver K L ⟶ X) :
      ∃ (P : Over (Spec (.of K))) (_ : ModObj A P) (_ : Over.IsTorsor A P) (α : X ⟶ P),
        Over.torsorDiffHom A α = δ ∧ IsAlbaneseTorsor A α
  ```
- **TB2-diff (the linear part of TB2, without a rational point).** There is an abelian variety
  `A` over `k` and a cocycle `δ : X ⊗ X ⟶ A` such that every cocycle `ε : X ⊗ X ⟶ B` to an
  abelian variety is `δ ≫ φ` for a unique homomorphism `φ : A ⟶ B`
  (`IsAlbaneseCocycle δ`). Here *cocycle* means `ε(x, y) ε(y, z) = ε(x, z)` on all points
  (`Over.IsCocycle`). If `(P, α)` is as in TB2, then `δ(x, y) = α x - α y` and `A = Alb⁰(X)`.
  In Lean:

  ```lean
  theorem AlgebraicGeometry.Over.exists_isAlbaneseCocycle_of_iso_proj
      (X : Over (Spec (.of k))) [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom]
      [QuasiCompact X.hom] [IsDomain S] [Algebra.FiniteType k S]
      (h𝒜 : Algebra.adjoin k (𝒜 1 : Set S) = ⊤) (e : X ≅ Proj.over 𝒜) :
      ∃ (A : Over (Spec (.of k))) (_ : GrpObj A) (δ : X ⊗ X ⟶ A), IsAlbaneseCocycle δ
  ```

**What each formulation gives.** Let `C` be a smooth projective curve of genus `g` over `k`,
possibly without a `k`-point.
- *TB2-diff* (staging) gives `A = Alb⁰(C)` over `k` (classically `Jac(C)`; neither mathlib nor
  staging has a Jacobian, so this identification is not formalised), with the universal difference
  morphism `δ : C ⊗ C ⟶ Jac(C)`, `(x, y) ↦ [x - y]`. Every morphism `β` from `C` to a torsor `T`
  under an abelian variety `B` gives a unique homomorphism `φ : Jac(C) ⟶ B` with
  `β x - β y = φ (δ(x, y))` (`IsAlbaneseCocycle.existsUnique_torsor`). For genus 1, `Jac(C)` is
  the elliptic curve `E` of which `C` is a torsor. With a rational point it gives TB1
  (`IsAlbaneseCocycle.isAlbaneseHom`).
- On its own it does *not* give the torsor `Alb¹(C) = Pic¹(C)`, the morphism `C ⟶ Pic¹(C)`, or the
  class of `Pic¹(C)` in `H¹(k, Jac(C))` (period, index). No information is lost, though: `(A, δ)`
  determines `P` up to unique isomorphism (C3), and its class is `σ ↦ δ(σx, x)` for any `x ∈ X(kˢ)`,
  so period and index are determined by `δ`; what is missing is the construction of `P`. For genus 1
  it does not identify `C` with `Alb¹(C)`. *Given* a torsor `P` with `α : C ⟶ P` whose differences
  are `δ`, the factorisation `u : P ⟶ T` of `β` follows (C3, staging), so the only missing piece is
  the existence of `P`.
- *TB2 in full* gives all of this. It needs the torsor `P` as a scheme: **staging** (stage 24) by
  C4, `IsAlbaneseCocycle.exists_isAlbaneseTorsor` and `Over.exists_isAlbaneseTorsor_of_iso_proj`.
- *Base change.* For a finite Galois extension `L/k` such that `X_L` has an Albanese cocycle
  (e.g. in characteristic 0 if `X_{k̄}` is projective), `A_L` with `δ_L` is the Albanese variety
  of `X_L` (C6, **staging**: `IsAlbaneseCocycle.pullback_of_isGalois`), and so is `A_{k̄}` with
  `δ_{k̄}` for perfect `k` (C6, **staging**, stage 27). Hence the Albanese morphism (with a rational
  point) and the Albanese torsor `P` base-change to those of `X_L` and of `X_{k̄}`, and
  `P_{k̄} ≅ A_{k̄}` turns `α_{k̄}` into the Albanese morphism of `X_{k̄}` (C6, **staging**,
  stage 28).

**What mathlib has.**
- Base change: `Over.pullback` with its (oplax/lax) monoidal structure
  (`Mathlib/CategoryTheory/Monoidal/Cartesian/Over.lean`), so it maps group objects to group
  objects (`Functor.mapGrp`, `Mathlib/CategoryTheory/Monoidal/Grp.lean`). Abelian varieties
  are stable under base change: `IsAbelianVariety.pullback` (**staging**).
- Fields: `separableClosure`, `IsSepClosed`, `AlgebraicClosure`, finite and infinite Galois theory
  (`Mathlib/FieldTheory/Galois/`, Krull topology).
- Descent: the fpqc and fppf topologies are subcanonical (`AlgebraicGeometry/Sites/Fpqc.lean`),
  so *morphisms* descend along `Spec K ⟶ Spec k`. Isomorphisms, open immersions, universally
  closed, universally injective and surjective morphisms descend along fpqc coverings
  (`Morphisms/FlatDescent.lean`). There is abstract descent data
  (`CategoryTheory/Sites/Descent/`).
- Missing: effective descent for schemes (Galois descent of quasi-projective schemes with descent
  data), torsors under group schemes, and the behaviour of `IsAlbaneseHom` under base change.
  Mathlib does not have the Albanese of `X_K` for an extension `K/k` either.

**Routes.**
- *(B-descent) Galois descent from `kˢ` or `k̄`.* Construct `Alb(X_{k̄})` and use its uniqueness
  (L12) to get descent data. This needs effective descent of the abelian variety, missing in
  mathlib (~4000–6500; no ample line bundles are needed, since abelian varieties over a field
  have Galois-stable affine covers by the translation argument of §8, D5). For
  imperfect `k`, `k̄/k` is not Galois. `kˢ/k` is Galois, but the existence theorem over a
  separably closed, imperfect field needs another argument: closed points are not `kˢ`-points,
  and geometric integrality does not reduce to separable base change. Over `k̄`, one also needs
  that the Albanese commutes with the purely inseparable extension `k̄/kˢ`. This is true, but it
  is a theorem of its own (Grothendieck, FGA, for proper `X`; Schröer, *Albanese maps for open
  algebraic spaces*, arXiv:2204.02613, in general).
- *(B-direct) Construct over `k`, check after base change.* In this route **nothing is
  descended**: no scheme and no morphism over `k̄` is brought down to `k`. The Albanese morphism
  `α` is built over `k` by the T₀ argument (Serre, Th. 2 b), which works over any field once it
  has a dimension bound, a base point `x₀ : X(k)`, the generated abelian subvarieties, and I4
  over `k`:
  - the generated abelian subvarieties (`Group/Generated.lean`, stages 6–8) already have no
    `IsAlgClosed`;
  - take a maximal generating `α : X ⟶ A` (Th. 1 over `k`, from the degree bound
    `Over.exists_degree_le_of_isGenerating`, which holds over any field, and I4 over `k`) with
    `dim A` maximal (the dimension bound B5);
  - for `g : X ⟶ B` with `g(x₀) = 0`, factor `(α, g) : X ⟶ A × B` through the abelian
    subvariety `C ⊆ A × B` it generates. The projection `C ⟶ A` is surjective (`α` is
    generating) and `dim C ≤ dim A` (maximality of `dim A`), so it is a `k`-isogeny, and by
    maximality of `α` an isomorphism. Then `g = α ≫ (pr_A|_C)⁻¹ ≫ pr_B`.

  Base change to `k̄`, along the fpqc covering `Spec k̄ ⟶ Spec k`, is used only to *check
  properties* of objects already defined over `k`: equalities of morphisms (for L5, B2) and
  `IsIso` (for I4, B3), and the dimension bound (B5). Mathlib's fpqc
  results (descent of equality of morphisms and of isomorphisms) are enough for this:
  - **B1. Base change of group objects and homomorphisms.** `Over.pullback` maps `GrpObj`,
    `IsMonHom`, `IsTranslatedHom` and generating morphisms to the same. — **staging**
    (stage 16), ~350 lines in total:
    - group objects and homomorphisms: mathlib (`Functor.grpObjObj`, `Functor.map.instIsMonHom`);
      translated homomorphisms: `IsTranslatedHom.pullback_map`; abelian varieties:
      `IsAbelianVariety.pullback`;
    - base change along a quasi-compact, surjective, flat morphism is faithful:
      `Over.faithful_pullback`;
    - the scheme-theoretic image commutes with flat base change:
      `Scheme.Hom.ker_pullbackSnd_of_flat`, `Scheme.Hom.imagePullbackSndIso`,
      `Scheme.Hom.closure_range_pullbackSnd_of_flat`, for any quasi-compact morphism and any
      flat base change, not only for field extensions;
    - dimension is invariant under field extension:
      `Algebra.FiniteType.ringKrullDim_tensorProduct_field` (`dim (K ⊗_k A) = dim A`, by Noether
      normalization) and `topologicalKrullDim_pullback_field` (`dim X_K = dim X` for `X` locally of
      finite type over `k`);
    - generated abelian subvarieties commute with base change:
      `Over.diffSourceComparison_sumDiffHom`, `Over.range_generatedι_pullback_map` (the generated
      subvariety of `g_L` is the preimage of that of `g`) and `Over.isGenerating_pullback_map_iff`.

    The function field of `C_{k̄}` (`k(C) ⊗_k k̄` a domain with fraction field `k̄(C_{k̄})`) was
    planned for B3; it is not needed, see B3.
  - **B2. L5 over `k`.** `h : A ⟶ B` with `h(0) = 0` is a homomorphism: the two morphisms
    `A ⊗ A ⟶ B` agree after base change to `k̄` (L5 there), hence agree. — **staging** (stage 16):
    `IsAbelianVariety.isMonHom_of_one_comp_of_field`, `IsAbelianVariety.isTranslatedHom_of_field`,
    via `IsAbelianVariety.isMonHom_of_isMonHom_pullback_map`.
  - **B3. I4 over `k`.** A dominant homomorphism `q : C ⟶ A` of abelian varieties of degree one is
    an isomorphism. — **staging** (stage 16): `IsAbelianVariety.isIso_of_degree_eq_one_of_field`.
    The proof avoids the base change of degrees: `q` is an isomorphism over a nonempty open `U ⊆ A`
    (spreading out), hence `q_{k̄}` is one over the preimage of `U`
    (`isIso_morphismRestrict_of_isPullback`), hence `q_{k̄}` is an isomorphism (the translation
    argument over `k̄`, `IsAbelianVariety.isIso_of_isIso_morphismRestrict`), and `IsIso` descends
    along `Spec k̄ ⟶ Spec k` (`descendsAlong_isomorphisms_surjective_inf_flat_inf_quasicompact`).
  - **B4. L3 over `k`.** `Γ(X, 𝒪_X) = k` for `X` proper and geometrically integral, needed only
    if rigidity is redone over `k`. B2 avoids it. — not needed.
  - **B5. Dimension bound over `k`, by base change.**
    - **B5a (formal part).** If `g : X ⟶ B` is generating, so is `g_{k̄}` (B1), and
      `dim B = dim B_{k̄}` (B1), so a bound for `X_{k̄}` is a bound for `X`. — **staging**
      (stage 16): `Over.exists_forall_topologicalKrullDim_le_of_pullback`. No invariant forms
      over `k` and no comparison `Ω¹_reg(X) ⊗ k̄ ⊆ Ω¹_reg(X_{k̄})` are needed, and finite `k` is
      handled too (`k̄` is infinite).
    - **B5b (projective `X`).** For `X ≅ Proj S` over `k`, `X_{k̄} ≅ Proj (S ⊗_k k̄)` (mathlib has
      the graded algebra `GradedAlgebra.baseChange` and functoriality `Proj.map`, but not this
      isomorphism; it is local on the charts, `(S ⊗_k k̄)_(f) ≅ S_(f) ⊗_k k̄`), and `S ⊗_k k̄` is
      still a domain of finite type generated in degree `1`. For the domain property: `S` embeds
      into `S_{y₀} ≅ S_(y₀)[t, t⁻¹]` for `y₀ ∈ S₁` nonzero, so `S ⊗_k k̄` embeds into
      `(S_(y₀) ⊗_k k̄)[t, t⁻¹]`, and `S_(y₀) ⊗_k k̄` is a ring of sections of the integral scheme
      `X_{k̄}`. — **staging** (stage 38, ~500 lines; the domain property by homogeneous elements
      instead of Laurent polynomials): `Proj.isPullback_baseChangeMap` (any flat `R → S`),
      `Proj.pullbackOverIso`, `Proj.isDomain_tensorProduct`, `Proj.adjoin_baseChange_eq_top`. It
      replaces B5c for TB1, which needs separability of the charts and hence characteristic 0.
    - **B5c (projective `X`, by base change of the charts).** Instead of base-changing `Proj`,
      base-change the chart data of stage 14. The preimage in `X_{k̄}` of an affine open `U` of `X`
      is affine with sections `k̄ ⊗_k Γ(X, U)` (mathlib's `isIso_pushoutSection_of_isAffineOpen`;
      `exists_algEquiv_tensorProduct_appLE_pullback_fst`). Integrality of `Γ(U)` over `k[u]` gives
      integrality of `k̄ ⊗ Γ(U)` over `k̄[u]` (`isIntegral_germToFunctionField_pullbackFst`);
      algebraic independence of `u` survives by flatness (`AlgebraicIndependent.one_tmul`,
      `algebraicIndependent_functionFieldMap_pullbackFst`); `k̄(X_{k̄})` is finite over `k̄(u)`
      because `X_{k̄}` is integral and of finite type
      (`Scheme.Hom.finiteDimensional_functionField_of_isIntegral_germ`); separability is automatic
      in characteristic 0. Then the two-chart criterion applies to `X_{k̄}`
      (`Over.finiteDimensional_regularForms_pullback_of_charts`, and
      `Over.finiteDimensional_regularForms_pullback_of_isEmpty` in dimension 0). — **staging**
      (stage 17): `Proj.finiteDimensional_regularForms_pullback`, ~580 lines.
  - **B6. T₀ and T over `k`.** `Over.exists_isAlbaneseHom` with `x₀ : X(k)` an explicit hypothesis
    instead of the Nullstellensatz; the rest of the proof is the argument above, formal given B2,
    B3, B5 and the generated abelian subvarieties of stages 6–8, which are already constructed over
    any field. — **staging** (stage 16): `Over.exists_isAlbaneseHom_of_point` (both boundedness
    hypotheses), `Over.exists_isAlbaneseHom_of_point_of_forall_topologicalKrullDim_le` (dimension
    bound only), and `Over.exists_isAlbaneseHom_of_pullback` (`X` has an Albanese morphism with
    `x₀ ↦ 0` if `X_L` has one for some field `L ⊇ k`). The algebraically closed
    `Over.exists_isAlbaneseHom` is now a corollary.
  - **TB1 in characteristic 0.** — **staging** for projective `X`: for `X ≅ Proj S` over `k`
    (stage 17, by B5c; since stage 38 in every characteristic, by B5b and §7A):
    `Over.exists_isAlbaneseHom_of_point_of_iso_proj`; for `X` whose base change to an
    algebraically closed extension is projective (stage 16):
    `Over.exists_isAlbaneseHom_of_pullback_iso_proj`.

  Total for TB1 in characteristic 0 for projective `X` (and for perfect `k` once (A) is done):
  stage 16 took ~650 lines, stage 17 ~580.
- *(TB2) Torsors.* Formulated so that no scheme is descended before C4. Nodes (statement —
  dependencies — status — size of the missing part):
  - **C1. Cocycles and torsors.** Cocycles `X ⊗ X ⟶ B`, stable under homomorphisms, products and
    base change; with a rational point, every cocycle is `diffHom (ε(-, x₀))`. A torsor under
    `A` is a nonempty `P` with `ModObj A P` (mathlib) such that `(a, p) ↦ (a • p, p)` is an
    isomorphism (`ModObj.leftSMul`, mathlib); the difference `p - q` and the difference cocycle
    of `β : X ⟶ P`. — **staging** (stage 18): `Over.IsCocycle`, `Over.IsCocycle.pullback`,
    `Over.IsCocycle.eq_diffHom`, `Over.IsTorsor`, `Over.torsorDiv`, `Over.torsorDiffHom`,
    `Over.isCocycle_torsorDiffHom`, `Over.IsTorsor.regular`, ~350 lines.
  - **C2. TB2-diff.** The T₀ argument for generating cocycles on `X ⊗ X` instead of morphisms
    from `X` sending `x₀` to `0`: a cocycle factors through the abelian subvariety it generates
    without a base point (`Over.cocycleLift`), and the generated abelian subvarieties, degree
    bounds and I4 over `k` are those of stages 6–8 and 16 applied to `X ⊗ X`. The dimension bound
    for cocycles comes from `X_{k̄}`: the base change of a cocycle is a cocycle on `X_{k̄}`, which
    has a `k̄`-point, so it is `diffHom g` for a morphism `g` from `X_{k̄}`
    (`Over.exists_forall_isCocycle_topologicalKrullDim_le_of_pullback`). — **staging**
    (stage 18): `Over.exists_isAlbaneseCocycle`, `Over.exists_isAlbaneseCocycle_of_pullback`,
    `Over.exists_isAlbaneseCocycle_of_iso_proj`, `IsAlbaneseCocycle.existsUnique_torsor`,
    `IsAlbaneseCocycle.isAlbaneseHom`, `IsAlbaneseCocycle.existsUnique_iso`, ~420 lines.
  - **C3. The torsor, if it exists, is universal.** If `P` is a torsor under `A` and
    `α : X ⟶ P` has `torsorDiffHom α = δ` for an Albanese cocycle `δ`, then `(P, α)` is as in
    TB2. Given `β : X ⟶ T` and `φ` from C2, `u(p) = φ(p - α x) • β x` on `P ⊗ X` does not
    depend on `x` (cocycle identity), so it descends along the projection `P ⊗ X ⟶ P`, which is
    an fpqc covering (base change of `X ⟶ Spec k`: flat, surjective, quasi-compact). This is
    descent of *morphisms* only: mathlib's fpqc topology is subcanonical
    (`AlgebraicGeometry/Sites/Fpqc.lean`), so morphisms descend along fpqc coverings. Uniqueness
    of `u` likewise. — **staging** (stage 18): `IsAlbaneseTorsor`,
    `IsAlbaneseCocycle.isAlbaneseTorsor`, with the descent lemma `Over.exists_fst_comp_eq`
    (mathlib's `EffectiveEpi` instance for quasi-compact, surjective, flat morphisms), and
    `IsAlbaneseCocycle.isAlbaneseTorsor_regular` (with a rational point, `P = A`), ~150 lines.
  - **C4. Existence of the torsor by Galois descent.** Over a perfect field, `X` has a point over a
    finite Galois `L/k` (the residue field of a closed point is finite and separable;
    `exists_fromSpec_isGalois_of_perfectField`); over any field, so does every nonempty
    geometrically reduced `X` locally of finite type (stage 29,
    `exists_fromSpec_isGalois_of_geometricallyReduced`: its smooth locus is dense). Over `L`,
    `P_L = A_L` with `α_L = δ_L(-, x₀)`. For
    `σ ∈ Gal(L/k)`, the descent datum is `σ^*`-twisting composed with translation by
    `δ_L(x₀, x₀^σ)`; the cocycle condition is the cocycle identity of `δ`. Then `P` is the descent
    of `A_L` with this datum. *mathlib:* descent data in the abstract
    (`CategoryTheory/Sites/Descent/`), Galois theory, but no effective descent for schemes, not even
    for affine schemes along `Spec L ⟶ Spec k`. Effective descent of affine schemes along a finite
    Galois extension (Galois-invariants of algebras, Speiser's lemma for modules): ~800–1500.
    Abelian varieties are not affine, so one descends a cover of `A_L` by affine opens stable under
    the twisted action and glues. Such a cover exists without line bundles: every finite set of
    points of a smooth group variety lies in an affine open (translate by a point over a finite
    Galois extension; such points are dense; §8, D5), so every orbit of the twisted action lies in a
    stable affine. The detailed plan is §8: affine descent (D1) is **staging** (stage 19), Galois
    descent of modules and algebras (D3a) and of schemes with a stable affine cover, with descent of
    morphisms (D3b), and stable affine covers from finite sets of points (D2's reduction) are
    **staging** (stages 20–22), and stable affine covers for every semilinear action on a smooth
    group variety (D5) are **staging** (stage 23), and the twist and the torsor (D4) are **staging**
    (stage 24). Projectivity of abelian varieties and homogeneous prime avoidance are not needed. —
    **staging** (stage 24): `IsAlbaneseCocycle.exists_isAlbaneseTorsor` (any field, given a point
    over a finite Galois extension), `Over.exists_isAlbaneseTorsor_of_iso_proj` (projective `X`,
    characteristic 0), `Over.exists_isAlbaneseTorsor_of_pullback_iso_proj` (`X_{k̄}` projective,
    characteristic 0), with `Over.IsCocycle.torsorMap`, `Over.IsCocycle.torsorDiffHom_torsorMap`
    (every cocycle `X ⊗ X ⟶ A` with such a point is the difference cocycle of a morphism to a
    torsor) and `exists_fromSpec_isGalois_of_perfectField`, ~130 lines on top of D4. Over any
    field, for `X` geometrically reduced (stage 29):
    `IsAlbaneseCocycle.exists_isAlbaneseTorsor_of_geometricallyReduced`,
    `Over.exists_isAlbaneseTorsor_of_pullback`.
  - **C5. Existence of the torsor as a quotient.** `P = (X ⊗ A)/R` for the flat equivalence
    relation `(x, a) ∼ (y, a + δ(x, y))` (then `α x` is the class of `(x, 0)`), or `P` as an fppf
    sheaf, represented after the fact. mathlib has no quotients of schemes by flat equivalence
    relations or group actions and no representability results, so this is not cheaper than
    C4. Effective descent of the trivial torsor `A_X` along `X ⟶ Spec k`, with the
    descent datum `δ`, is the most direct construction, but it is descent along a non-finite
    morphism and is strictly harder than C4. — not recommended.
  - **C6. Base change of TB2-diff (= base-change compatibility of TB1).** `A_{k̄}` with the
    base-changed cocycle is the Albanese of `X_{k̄}` (so after base change to a field with a
    point, `P_L ≅ A_L` compatibly with `α`; (P3) below). This has nothing to do with the missing
    rational point. By C2 over `k̄`, there is a comparison homomorphism `Alb(X_{k̄}) ⟶ A_{k̄}`, and
    it is an isomorphism if and only if `dim A = dim Alb(X_{k̄})` and the degree is 1. The tempting
    argument "the generated abelian subvariety of maximal dimension is defined over `k`, so
    descend it" does *not* work: that subvariety is a closed subscheme of `Alb(X_{k̄})`, an
    abelian variety over `k̄`, and there is no ambient variety over `k` to descend it into.
    Equal dimensions give only an isogeny, and degree 1 needs that maximality over `k̄` follows
    from maximality over `k`. So C6 needs descent of *objects*. The other routes (a Weil
    restriction `R_{L/k}(Alb(X_L))`, or a quotient `A/H₀` by a finite subgroup that descends,
    using the dual isogeny) need Weil restrictions or quotients of group schemes, neither of
    which is in mathlib. The route taken is Galois descent of `Alb(X_L)` itself, for a finite
    Galois `L/k`:
    1. *The descent datum* (L12). A semilinear action `ρ` of `G` on a scheme `Y` over `L`
       induces a semilinear action on the target `A'` of an Albanese cocycle `δ' : Y ⊗ Y ⟶ A'`:
       for `σ ∈ G`, the conjugate `(y, y') ↦ δ'(σ y, σ y')`, with values in the base change
       `A'^σ` of `A'` along `Spec σ`, is a cocycle, so it is `δ' ≫ φ_σ` for a unique
       homomorphism `φ_σ : A' ⟶ A'^σ`, and `act σ` is `φ_σ` followed by the projection
       `A'^σ ⟶ A'`. The action axioms come from uniqueness: a morphism `A' ⟶ A'` over `Spec 1`
       fixing `δ'` is the identity (by rigidity it is a homomorphism, then by the universal
       property). The action is by homomorphisms and is the unique one making `δ'` equivariant.
       `A'` is a smooth group variety, so it has a stable affine cover (§8, D5).
    2. *Descent of group schemes and abelian varieties* (§8, D6). The descent `A'₀` of a group
       scheme with a semilinear action by homomorphisms is a group scheme over `k`, with
       `(A'₀)_L ≅ A'` as group schemes, and it is an abelian variety if `A'` is.
    3. *Descent of the Albanese variety.* For `Y = X_L` with the action through `L`, `δ'`
       descends to a cocycle `δ₀ : X ⊗ X ⟶ A'₀`, and `δ₀` is an Albanese cocycle of `X`: a
       cocycle `ε : X ⊗ X ⟶ B` to an abelian variety over `k` gives `ε_L = δ' ≫ φ`, `φ` is
       equivariant by the uniqueness in the universal property of `δ'` (applied to
       `act σ ≫ φ ≫ σ⁻¹_B`), so it descends to `A'₀ ⟶ B`; uniqueness holds after base change.
    4. *Comparison.* By uniqueness of Albanese cocycles over `k`, `(A, δ) ≅ (A'₀, δ₀)`, so
       `δ_L ≅ δ'` is an Albanese cocycle of `X_L`.

    — **staging** (stage 25) for finite Galois `L/k`, over any field (no characteristic assumption),
    given an Albanese cocycle of `X_L`: in
    `MathlibStaging/AlgebraicGeometry/AlgClosed/AlbaneseGalois.lean`,
    `IsAlbaneseCocycle.galoisAction`, `IsAlbaneseCocycle.isEquivariant_galoisAction`,
    `IsAlbaneseCocycle.isEquivariant_galoisAction_μ`, `IsAlbaneseCocycle.galoisAction_unique`,
    `IsAlbaneseCocycle.hasStableAffineCover_galoisAction`, the rigidity lemmas
    `IsAlbaneseCocycle.isMonHom_of_isCocycle_comp`, `IsAlbaneseCocycle.eq_of_comp_eq`,
    `IsAlbaneseCocycle.eq_id_of_comp_eq`, `IsAlbaneseCocycle.comp_iso`, the descent
    `descentCocycle`, `isAlbaneseCocycle_descentCocycle`, `Over.galoisDescMap` (equivariant
    morphisms `Z_L ⟶ W_L` descend), and the results
    `IsAlbaneseCocycle.exists_isAlbaneseCocycle_of_isGaloisGroup` (if `X_L` has an Albanese cocycle,
    so has `X`, and its base change is the one of `X_L`),
    `IsAlbaneseCocycle.pullback_of_isGaloisGroup`, `IsAlbaneseCocycle.pullback_of_isGalois` (`δ_L`
    is an Albanese cocycle of `X_L`), `IsAlbaneseCocycle.isAlbaneseHom_pullback_of_isGalois` (with a
    rational point, the Albanese morphism base-changes); in characteristic 0 for `X` whose base
    change to an algebraically closed extension of `L` is projective,
    `Over.isAlbaneseCocycle_pullback_of_pullback_iso_proj` (in `RegularForms.lean`). Examples in
    `AlbaneseGaloisExamples.lean`. ~600 lines, plus ~400 for D6.

    *The passage from finite Galois `L` to `k̄`* (done in stages 26–28, for perfect `k`, so
    that `k̄ = kˢ` is the filtered union of the finite Galois `L`, and `Spec k̄` is the limit of
    the `Spec L` with affine, finite étale transition maps):
    - (P1) *Spreading out.* An abelian variety `B` over `k̄` with a cocycle
      `ε : X_{k̄} ⊗ X_{k̄} ⟶ B` is the base change of an abelian variety `B_L` with a cocycle
      `ε_L : X_L ⊗ X_L ⟶ B_L`, for some finite Galois `L ⊆ k̄`; and two homomorphisms
      `A_{k̄} ⟶ B` are base changes of homomorphisms over some `L`. This is EGA IV 8.8.2
      (schemes and morphisms of finite presentation over a limit descend to a finite stage) for
      `Spec k̄ = lim Spec L`. Only the existence of a finitely presented model `B_L` with its
      group law and `ε_L` is needed: properness and geometric integrality of `B_L` then follow
      from those of `B` by fpqc descent along `Spec k̄ ⟶ Spec L`, which is done (separatedness
      and universal closedness: `descendsAlong_isSeparated_surjective_inf_flat_inf_quasicompact`
      and mathlib; geometric integrality: `GeometricallyIntegral.of_isPullback_spec`), and the
      group axioms and the cocycle identity hold after the faithful base change, hence over `L`.
      Split into:
      - (P1a) *Morphisms* (EGA IV 8.8.2 (i)). Mathlib has the descent of morphisms into a scheme
        locally of finite presentation
        (`Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation`,
        `Scheme.exists_hom_hom_comp_eq_comp_of_locallyOfFiniteType`,
        `Scheme.preservesColimit_yoneda`). — **staging** (stage 26), in the form needed for models,
        in the mirror `MathlibStaging/AlgebraicGeometry/AffineTransitionLimit.lean`:
        `baseChangeDiagram`, `baseChangeCone`, `isLimitBaseChangeCone` (base change commutes with
        cofiltered limits), `Scheme.exists_hom_of_isLimit`, `Scheme.exists_map_comp_eq_of_isLimit`,
        `baseChangeDiagramLift`, `Scheme.exists_iso_of_isLimit` (isomorphic base changes of finitely
        presented models are isomorphic at a finite stage).
      - (P1b) *Affine objects* (EGA IV 8.8.2 (ii), affine case). — **staging** (stage 26):
        `CommRingCat.exists_isPushout_of_isColimit_of_finitePresentation` (mirror
        `Algebra/Category/Ring/FinitePresentation.lean`, via
        `Algebra.Presentation.ModelOfHasCoeffs`),
        `CommRingCat.exists_subset_range_ι_app_of_isColimit`,
        `Scheme.exists_isPullback_of_isAffine_of_isLimit`.
      - (P1c) *The limit `Spec k̄ = lim Spec L`.* — **staging** (stage 26):
        `FiniteGaloisIntermediateField.isColimitRingCocone` (since stage 39
        `IntermediateField.isColimitRingCocone`, for any exhausting directed family),
        `IntermediateField.specDiagram`, `.specCone`, `.isLimitSpecCone` (any exhausting directed
        family), with `FiniteGaloisIntermediateField.isLimitSpecCone` (any Galois `Ω/K`) and
        `FiniteIntermediateField.isLimitSpecCone` (any algebraic `Ω/K`); examples in
        `FiniteGaloisLimitExamples.lean`.
      - (P1d) *Non-affine objects* (EGA IV 8.8.2 (ii)). A qcqs `Y` of finite presentation over
        `lim Dⱼ` (all `Dⱼ` qcqs, affine transition maps) has a qcqs finitely presented model, by
        induction over finite unions of affine opens lying over affine opens of some `Dᵢ`: the
        intersection descends to quasi-compact opens of the two models (`exists_preimage_eq`),
        which are models of the intersection and hence isomorphic at a later stage
        (`Scheme.exists_iso_of_isLimit`), and the two models are glued as the pushout of two
        open immersions (quasi-separated by `Scheme.quasiSeparatedSpace_of_sup_eq_top`, base
        change checked on the open cover by `Scheme.isPullback_of_openCover`). — **staging**
        (stage 27), in the mirror `AffineTransitionLimit.lean`: `Scheme.LimitModel` (with `map`,
        `restrict`, `ofIso`, `exists_map_preimage_eq`, `exists_iso`, `exists_of_sup_eq_top`,
        `exists_sup`, `exists_of_isAffineOpen`, `exists_of_isCompact`, `exists_nonempty`),
        `Scheme.exists_isPullback_of_isLimit`; in the mirror `Gluing.lean`:
        `Scheme.exists_eq_of_pushout_inl_eq_inr`, `Scheme.pushout_inl_or_inr`,
        `Scheme.pushoutOpenCover`. ~550 lines (estimate was 600–900).
      - (P1e) *Group schemes and cocycles.* Morphisms and their equalities descend in terms of
        `Over.pullback` (`Over.exists_pullback_map_comp_eq_of_isLimit`,
        `Over.exists_pullback_map_eq_of_isLimit`, "from some stage on": `EventuallyAt`). For a
        group scheme `B` over `lim Dⱼ`, the descended unit, multiplication and inverse of a model
        induce the group structure of `B` (`Functor.IsGrpObjInduced`), so the group axioms hold
        after base change, hence at a later stage, where they define a group structure
        (`Functor.grpObjOfMap`) with `(B₀)_{lim} ≅ B` a group isomorphism
        (`Over.exists_grpObj_of_isLimit`, in `Group/LimitDescent.lean`; the categorical part in
        the mirror `CategoryTheory/Monoidal/Grp.lean`). Over a Galois `Ω/K`, the cocycle descends
        with it, its identity by faithfulness of base change (`IsCocycle.of_pullback`), and
        properness and geometric integrality of `B_L` by fpqc descent
        (`Over.exists_isCocycle_of_isGalois`, in `Group/FiniteGaloisLimit.lean`). — **staging**
        (stage 27), ~600 lines (estimate was 300–500).
    - (P2) *Assembly* — **staging** (stage 27, ~120 lines):
      `IsAlbaneseCocycle.pullback_of_forall_finiteGaloisIntermediateField` (any Galois `Ω/K` such
      that every `X_L` has an Albanese cocycle) and
      `IsAlbaneseCocycle.pullback_of_isAlgClosed_of_pullback_iso_proj` (characteristic 0, `Ω`
      algebraically closed, `X_Ω` projective), in `AlgClosed/AlbaneseGaloisLimit.lean`. Uniqueness
      needs no descent of homomorphisms: the base change of an Albanese cocycle is generating
      (`Over.isGenerating_μ_pullback_map`). Existence: for `ε` over `k̄`, take `L` as in (P1) (in
      characteristic 0 for `X_{k̄}` projective, `X_L` has an Albanese cocycle by
      `exists_isAlbaneseCocycle_of_pullback_iso_proj` over `L`), so `ε_L` factors through `δ_L`
      (`pullback_of_isGalois`), and the factorisation base-changes along `L ⊆ k̄`
      (`specPullbackIso`, i.e. `Over.pullbackCompIso`, which is mathlib's `Over.pullbackComp` by
      `Over.pullbackCompIso_eq_pullbackComp_symm`). The estimate was ~200–400.
    - (P3) *TB1 and TB2 under base change* follow formally, for any field extension `L/K` such
      that the base change `δ_L` of the Albanese cocycle is an Albanese cocycle of `X_L`. With a
      rational point `x₀`, the base change of the Albanese morphism `x ↦ δ(x, x₀)` is the
      Albanese morphism of `X_L` (`IsAlbaneseCocycle.isAlbaneseHom_pullback_map`). The module
      structure and the torsor condition are transported along `Over.pullback`
      (`Functor.modObjObj` for lax monoidal functors, in the mirror
      `CategoryTheory/Monoidal/Mod.lean`; `Functor.isIso_leftSMul_obj` in the mirror
      `CategoryTheory/Monoidal/Cartesian/Mod.lean`; `Over.IsTorsor.pullback`), and so are the
      differences (`Over.torsorDiffHom_pullback_map`), so for `α : X ⟶ P` with differences `δ`,
      `α_L : X_L ⟶ P_L` is an Albanese torsor of `X_L` by C3 over `L`
      (`IsAlbaneseCocycle.isAlbaneseTorsor_pullback_map`). A torsor with a point `p₀` is
      isomorphic to `A` by `p ↦ p - p₀` (`Over.torsorIsoOfPoint`, equivariant for the action of
      `A` on itself), and for `p₀ = α x₀` this turns `α` into the Albanese morphism
      (`IsAlbaneseCocycle.isAlbaneseHom_comp_torsorIsoOfPoint`). For finite Galois `L`:
      `IsAlbaneseCocycle.isAlbaneseHom_pullback_of_isGalois`,
      `IsAlbaneseCocycle.isAlbaneseTorsor_pullback_of_isGalois`; for `L = k̄` in characteristic 0
      with `X_{k̄}` projective:
      `IsAlbaneseCocycle.isAlbaneseHom_pullback_of_isAlgClosed_of_pullback_iso_proj` and
      `IsAlbaneseCocycle.isAlbaneseTorsor_pullback_of_isAlgClosed_of_pullback_iso_proj` (`α_{k̄}`
      is the Albanese torsor of `X_{k̄}`, and `P_{k̄} ≅ A_{k̄}` as torsors, turning `α_{k̄}` into
      the Albanese morphism of `X_{k̄}` for a `k̄`-point of `X_{k̄}`). — **staging** (stage 28),
      ~250 lines (estimate was 200–400).

  - **C7. Base change along purely inseparable extensions (`k̄/kˢ`).** *What is true*: for `X`
    proper and geometrically integral over `k` (e.g. projective), the Albanese cocycle `δ` of `X`
    base-changes to the Albanese cocycle of `X_L` for every field extension `L/k` (Grothendieck,
    FGA, via `Pic⁰`; Schröer, arXiv:2204.02613, in general; (check)). With C6 to `kˢ` (staging),
    the missing case is `L/K` purely inseparable, `K = kˢ`, `L = k̄`. *What the descent needs*:
    nothing is descended; it suffices that cocycles over `L` are dominated by base changes of
    cocycles over `K`.
    - (C7a) *Formal reduction.* If every cocycle `ε : X_L ⊗ X_L ⟶ B` to an abelian variety is
      `(ε₀)_L ≫ τ` for a cocycle `ε₀ : X ⊗ X ⟶ C` to an abelian variety over `K` and a
      homomorphism `τ : C_L ⟶ B`, then `δ_L` is an Albanese cocycle of `X_L` (`ε₀ = δ ≫ χ`, so
      `ε = δ_L ≫ χ_L ≫ τ`; uniqueness since `δ_L` is generating). — **staging** (stage 38):
      `IsAlbaneseCocycle.pullback_of_forall_exists`, any field extension.
    - (C7b) *Spreading out to a finite subextension.* For any algebraic `Ω/K`, `B` with `ε`
      comes from `B₀` with `ε₀` over a finite subextension `L₀`; and homomorphisms over `L₀` base
      change to `Ω`. This is (P1) for the directed system of all finite subextensions. —
      **staging** (stage 39): (P1c) and (P1e) are now stated for any directed family `E` of
      intermediate fields exhausting `Ω` (`IntermediateField.ringDiagram`, `.ringCocone`,
      `.isColimitRingCocone`, `.specDiagram`, `.specCone`, `.isLimitSpecCone`, `.specToBase`,
      `.specPullbackIso`; `Over.exists_isCocycle_of_directed`), with the finite Galois case
      (`FiniteGaloisIntermediateField.isLimitSpecCone`, `Over.exists_isCocycle_of_isGalois`) and
      the finite case (`FiniteIntermediateField`, `FiniteIntermediateField.isLimitSpecCone`,
      `Over.exists_isCocycle_of_isAlgebraic`) as specialisations. The mirror
      `FieldTheory/Galois/Profinite.lean` became redundant and was removed. ~150 lines.
    - (C7c) *Weil restriction* `R = R_{L/K}(Y)` for a finite free `K`-algebra `L` and `Y` over
      `Spec L` in which every finite set of points lies in an affine open (for example a smooth
      group variety, §8 D5: `Over.exists_isAffineOpen_subset`). — **staging** (stage 39), in
      `MathlibStaging/RingTheory/WeilRestriction.lean` and
      `MathlibStaging/AlgebraicGeometry/WeilRestriction.lean`, ~1250 lines (estimate was
      1500–2500):
      1. *Affine case, algebra.* For generators `v : σ → B` of an `L`-algebra `B` and a `K`-basis
         `b` of `L`, `Algebra.WeilRestriction b v` is the quotient of `K[X (s, k)]` by the
         `b`-coordinates of the relations after `X s ↦ ∑ₖ X (s, k) ⊗ bₖ`, with
         `Algebra.WeilRestriction.homEquiv : (W →ₐ[K] A) ≃ (B →ₐ[L] A ⊗[K] L)`, natural in `A`
         (`homEquiv_comp`), and of finite type for finite `σ` (`finiteType`).
      2. *Functor of points.* `WeilRestriction.functor K Y : T ↦ Σ (s : T ⟶ Spec K), Hom_L(T_L, Y)`
         on all schemes, a Zariski sheaf (`isSheaf_functor`; equality of points via
         `functor_ext`, `comp_snd_eq_of_map_eq`, `functor_ext_of_openCover`).
      3. *Charts.* For an affine open `U`, `chart K Y U = Spec W(Γ(Y, U))` (generators: a finite
         set if `Γ(Y, U)` is finitely generated, `generators`) with the universal point
         `chartPoint` represents the points landing in `U`, first on affine test schemes
         (`existsUnique_chart_spec`, through `ofAlgHom` and `pullback_map_pullbackSpecIso_hom`),
         then on all schemes by gluing over an affine cover (`existsUnique_chart`,
         `chart_hom_ext`). The induced `chartHom : yoneda (chart) ⟶ functor` is an open immersion
         of presheaves: the pullback along a point `x` of `T` is the open
         `preimageOpen x U = T ∖ p(T_L ∖ x⁻¹U)`, `p : T_L ⟶ T` finite hence closed
         (`isOpenImmersion_chartHom`, `range_subset_iff`).
      4. *Representability.* The fibres of `T_L ⟶ T` are finite, so the charts cover the functor
         when finite sets of points lie in affine opens (`exists_mem_preimageOpen`,
         `isLocallySurjective_sigmaDesc`); mathlib's `Scheme.LocalRepresentability` gives
         `isRepresentable_functor` and the glued representing scheme `glued K Y` with
         `representableByGlued`.
      5. *Universal property over `K`.* For any representing scheme, `obj h : Over (Spec K)` with
         the counit `counit h : R_L ⟶ Y`; `existsUnique_comp_counit` (every `T_L ⟶ Y` is
         `t_L ≫ counit` for a unique `t`) and `representableBy` (`Over.pullback` has a right
         adjoint at `Y`).
      6. *Group structure.* For a group scheme `Y`, `grpObj` via `GrpObj.ofRepresentableBy`, with
         `pullback_map_mul_comp_counit` and `pullback_map_one_comp_counit` (the adjunction is a
         group isomorphism); commutative if `Y` is (`isCommMonObj_obj`, in
         `AlgClosed/AlbanesePurelyInseparable.lean`).
      7. *Properties.* Separated if `Y` is (`isSeparated_obj`: two charts meet in the chart of the
         intersection, which is affine, `isAffine_pullback_toGlued`, so the glued scheme is
         quasi-separated, `quasiSeparatedSpace_glued`; uniqueness in the valuative criterion,
         `valuativeCriterion_uniqueness`, since base change of the scheme-theoretically dominant
         `Spec F ⟶ Spec V` along the flat `Spec L ⟶ Spec K` is right-cancellable for morphisms to
         a separated scheme, `pullback_map_cancel`,
         `ext_of_isSchemeTheoreticallyDominant_of_isSeparated`); locally of finite type if `Y`
         is (`locallyOfFiniteType_obj`); quasi-compact if `Y` is and `L/K` is a purely
         inseparable field extension (`quasiCompact_obj`, `compactSpace_glued`: `Spec L ⟶ Spec K`
         is universally injective, `universallyInjective_specMap`, so the fibres of `T_L ⟶ T` are
         points and finitely many charts suffice). *Optional:* quasi-compactness for every finite
         `L/K` needs `#Spec(F ⊗[K] L) ≤ [L : K]` and a compactness argument on `|Y|ⁿ`.
    - (C7d) *Generated abelian subvarieties in group schemes.* — **staging** (stage 39):
      `Group/Generated.lean` now assumes of the target `B` only `[IsCommMonObj B]`,
      `[IsSeparated B.hom]`, `[LocallyOfFiniteType B.hom]`, `[QuasiCompact B.hom]` for the
      construction of `generated g` and its group law (dimension bound through
      `topologicalKrullDim_ne_top_of_compactSpace` and
      `wellFoundedGT_irreducibleCloseds_of_compactSpace` in `Dimension.lean`, for non-integral
      schemes); `generated g` is an abelian variety if `B` is one (`generated.isAbelianVariety`) or
      if the source is universally closed (`generated.isAbelianVariety_of_universallyClosed`: the
      image of a universally closed scheme in a separated one is universally closed). For
      cocycles: `Over.exists_comp_eq_of_isCocycle` (a cocycle on a proper geometrically integral
      `X` into such a group scheme factors through an abelian subvariety, by a closed immersion
      that is a homomorphism). ~120 lines.
    - (C7e) *Assembly.* — **staging** (stage 39), in
      `MathlibStaging/AlgebraicGeometry/AlgClosed/AlbanesePurelyInseparable.lean`:
      `IsAlbaneseCocycle.exists_comp_eq_of_isPurelyInseparable` (over a finite purely
      inseparable `E/K`, every cocycle `ε'` on `X_E` to an abelian variety `B'` is `δ_E ≫ φ`:
      `φ = χ_E ≫ ι_E ≫ counit` for the adjoint `ε♯ : X ⊗ X ⟶ R_{E/K}(B')`, the abelian
      subvariety `C ⊆ R` it generates and `χ : A ⟶ C` from the Albanese property; `φ` is a
      homomorphism by rigidity), `IsAlbaneseCocycle.pullback_of_isPurelyInseparable` (any
      purely inseparable algebraic `Ω/K`, by C7b), `IsAlbaneseCocycle.iso_comp`, and
      **`IsAlbaneseCocycle.pullback_of_normal_of_iso_proj`**: for `X ≅ Proj S` over any field
      `K` and any normal `Ω/K` (e.g. `K̄`), `δ_Ω` is an Albanese cocycle of `X_Ω` (C6 to
      `Kˢ = separableClosure K Ω`, then C7 along `Ω/Kˢ`). Properness of `Proj S`:
      `Proj.isProper_toSpec` (with `Proj.mem_range_algebraMap_of_mem_zero`) and, for
      `X ≅ Proj S`, `Over.isProper_of_iso_proj`. ~250 lines. The morphism and torsor forms
      (`IsAlbaneseCocycle.isAlbaneseHom_pullback_of_normal_of_iso_proj`,
      `isAlbaneseTorsor_pullback_of_normal_of_iso_proj`,
      `isAlbaneseTorsor_pullback_of_isAlgClosure_of_iso_proj`) — **staging** (stage 40).

    The tempting shortcut by Frobenius twists does not suffice: for `L^q ⊆ K`, `σ : L → K`,
    `x ↦ x^q`, twisting a cocycle on `X_L` along `σ` and composing with the relative Frobenius
    `X ⟶ X^{(q)}` gives a cocycle over `K` whose base change is `F_{B/L} ∘ ε`, not `ε`. Applied to
    the Albanese cocycle `δ'` of `X_L`, it shows only that the comparison `φ : Alb(X_L) ⟶ A_L`
    (with `δ' ≫ φ = δ_L`) satisfies `φ ≫ ψ = F` for some `ψ`, i.e. `φ` is a purely inseparable
    isogeny of height at most `log_p q`; its degree is not forced to be `1` by such degree
    counts (they are symmetric in `φ` and `ψ`). Total for C7 (stage 39) ~1900 lines, dominated by
    the Weil restriction.

  **Status of TB1, TB2 and C6.** Over any field, in every characteristic, for `X` projective over
  `k` (stage 38, B5b) or with `X_{k̄}` projective (stage 37): TB1 with a rational point
  (`Over.exists_isAlbaneseHom_of_point_of_iso_proj`,
  `Over.exists_isAlbaneseHom_of_pullback_iso_proj_of_charP` and the characteristic-0 version),
  TB2-diff (`Over.exists_isAlbaneseCocycle_of_iso_proj`,
  `Over.exists_isAlbaneseCocycle_of_pullback_iso_proj_of_isAlgClosed`) and TB2
  (`Over.exists_isAlbaneseTorsor_of_iso_proj`,
  `Over.exists_isAlbaneseTorsor_of_pullback_iso_proj_of_charP` and the characteristic-0
  version). C6: to finite Galois extensions over any field (stage 25); to every Galois `Ω/k`, in
  particular `kˢ`, for `X` projective over `k`, any `k` (stage 38,
  `IsAlbaneseCocycle.pullback_of_iso_proj`); to `k̄` for perfect `k` with `X_{k̄}` projective
  (stages 26–28, every characteristic since stage 37); along purely inseparable algebraic
  extensions for proper `X`, and hence to every normal `Ω/k` (e.g. `k̄`) for `X` projective over
  any field `k` (stage 39, C7: `IsAlbaneseCocycle.pullback_of_isPurelyInseparable`,
  `IsAlbaneseCocycle.pullback_of_normal_of_iso_proj`). With the formal base change (P3) of
  morphisms and torsors, the Albanese morphism (with a rational point) and the Albanese torsor of
  `X ≅ Proj S` base-change to every normal `Ω/k` over any field, and over `k̄` the torsor becomes
  trivial (stage 40: `IsAlbaneseCocycle.isAlbaneseHom_pullback_of_normal_of_iso_proj`,
  `isAlbaneseTorsor_pullback_of_normal_of_iso_proj`,
  `isAlbaneseTorsor_pullback_of_isAlgClosure_of_iso_proj`).

  **What is left for the whole Albanese project.** Done: TB1 (with a rational point), TB2-diff
  and TB2 over any field in every characteristic for `X ≅ Proj S` over `k` (stages 30–38) and
  for `X_{k̄}` projective (stage 37); base change of all three to finite Galois extensions
  (stage 25), to every Galois extension for `X ≅ Proj S` (stage 38), to `k̄` for perfect `k`
  and `X_{k̄}` projective (stages 26–28, 37), and to every normal extension, e.g. `k̄`, over any
  field for `X ≅ Proj S` (stages 39–40, via C7). Remaining, roughly in order of cost:
  1. *Base change to `k̄` over an imperfect `k` when only `X_{k̄}` is projective* (~250–400
     lines). Plan: (a) C6 to `kˢ = separableClosure k k̄`: as in
     `IsAlbaneseCocycle.pullback_of_isAlgClosed_of_pullback_iso_proj`, apply
     `pullback_of_forall_finiteGaloisIntermediateField` to `kˢ/k`, where each `X_L` has an
     Albanese cocycle by `Over.exists_isAlbaneseCocycle_of_pullback_iso_proj_of_charP` (and the
     characteristic-0 version), since `(X_L)_{k̄} ≅ X_{k̄}`; only the cone `Spec k̄ → Spec L`
     must be routed through `kˢ` (~80). (b) Properness of `X_{kˢ}` from that of `X_{k̄}`:
     `Spec k̄ → Spec kˢ` is surjective, flat and quasi-compact, and mathlib descends universal
     closedness and local finite type along such maps (`Morphisms/FlatDescent.lean`,
     `LocalFlatDescent.lean`); separatedness needs closed immersions to descend, or the
     diagonal argument with universal closedness of `Spec k̄ → Spec kˢ` (~100–200). (c) C7 along
     `k̄/kˢ` by `IsAlbaneseCocycle.pullback_of_isPurelyInseparable`, and compose the two base
     changes as in `pullback_of_normal_of_iso_proj`, best after factoring that composition into
     a lemma `IsAlbaneseCocycle.pullback_comp` (~80); then the morphism and torsor forms as in
     stage 40 (~60).
  2. *Proper, non-projective `X` (TB1 over `k̄`)* (~1800–2800 lines). Plan: T₀ needs only a
     bound on the dimensions of the abelian varieties generated by morphisms `X ⟶ B`
     (`Over.exists_isAlbaneseHom_of_forall_topologicalKrullDim_le`). If `π : X' ⟶ X` is
     surjective from a projective variety `X'`, a generating `g : X ⟶ B` gives a generating
     `π ≫ g` (`IsGenerating.comp_of_isDominant`), so `dim B ≤ dim Alb(X')`
     (`IsAlbaneseHom.topologicalKrullDim_le`) and T₀ applies (~150). The missing input is
     Chow's lemma (a projective `X'` with a birational surjection onto a proper `X`; the
     standard proof embeds a finite affine cover into projective spaces and takes the closure
     of the graph in `X × ∏ ℙ^{nᵢ}`), absent from mathlib (~1500–2500 with the needed projective
     space API). TB2 and C6 then follow as for projective `X`, with item 1 for imperfect `k`.
  3. *T as stated: rational maps and arbitrary varieties* (~4000–8000 lines, §3). Plan: reduce
     to a normal projective (or proper, item 2) model of the function field, where a rational
     map to an abelian variety is defined in codimension `1` (L6a, ~600: codimension-`1` local
     rings of normal noetherian schemes are DVRs, then the valuative criterion), and redo the
     dimension bound of route D for partial maps (pull back invariant differentials along the
     domain and extend them in codimension `1`, ~1000–2000). The rational-map universal
     property `IsAlbaneseMap` then follows formally from the morphism version on the domain
     (L12, L13, `range_generatedι_partialMapHom_eq`). Full Weil extension (L6b, ~3000–4000,
     with "regular local rings are UFDs") is needed only for statements about morphisms such as
     L14, see the open question under L6. A compactification of a non-quasi-projective variety
     (Nagata) is out of reach; for quasi-projective `X` the closure in `ℙⁿ` suffices.
  4. *Optional foundations* (each ~150–300 lines): the Weil restriction along purely inseparable
     `L/K` assuming only that points lie in affine opens (change the hypothesis of
     `WeilRestriction.representableByGlued`: for such `L/K` the fibre of `T_L ⟶ T` over a point
     is a single point); quasi-compactness of Weil restrictions along finite separable
     extensions.
  5. *Upstreaming*: the mirror files (`Comma/Over/Pullback.lean`, `Monoidal/Grp.lean`,
     `FieldTheory/Galois/Profinite.lean`, `AffineTransitionLimit.lean`,
     `RingTheory/GradedAlgebra/TensorProduct.lean`, `RingTheory/WeilRestriction.lean`, …) are
     ready to be proposed to mathlib file by file.

**Recommendation.**
1. TB1 for characteristic 0 by B-direct (B1–B6, with B5c for projective `X`; done). `α` is
   constructed over `k` by the T₀ argument; base change to `k̄` only checks equalities of morphisms,
   `IsIso` and the dimension bound. It reuses the stage 9–14 machinery and mathlib's fpqc descent of
   equalities of morphisms and of isomorphisms, and needs no effective descent.
2. (A): A5 and A6 (small, also make the projective finiteness characteristic-free for perfect
   `k`), then A7, then A4 (the main new mathematics, Serre's Th. 3 with exposé 6).
3. TB2: TB2-diff and the universality of a torsor realising it (stage 18, C1–C3) and the
   torsor itself (C4, stage 24, by the Galois descent of §8: D1–D5 and D4) are done, for
   projective `X` in characteristic 0. The base-change comparison C6 is done for finite Galois
   extensions (stage 25, by Galois descent of `Alb(X_L)`) and to `k̄` for perfect `k` (stages
   26–27, by spreading out along `Spec k̄ = lim Spec L`), with the base change of TB1 and of the
   torsor TB2 (stage 28). The torsor step holds over any field (stage 29). Since stage 38, TB1,
   TB2-diff and TB2 hold for `X` projective over any field in every characteristic, with C6 to
   `kˢ`; since stage 39 also C6 to `k̄` over any field (C7, through Weil restrictions).

## 8. Effective descent of schemes

C4 (the torsor `P`) and C6 (base change of TB2-diff) both need *effective descent of objects*:
a scheme over a finite Galois extension `L/k` with Galois descent data is the base change of a
scheme over `k`. Mathlib has descent of *morphisms* (the fpqc topology is subcanonical,
`AlgebraicGeometry/Sites/Fpqc.lean`), descent of properties of morphisms
(`Morphisms/FlatDescent.lean`) and abstract descent data (`CategoryTheory/Sites/Descent/`), but no
effective descent of objects, not even for affine schemes. This section plans it as a foundations
project, independent of the Albanese variety; most nodes are natural mathlib contributions.

### 8.0 What mathlib has

- `ModuleCat.comonadicExtendScalars` (`Algebra/Category/ModuleCat/Descent.lean`): extension of
  scalars along a faithfully flat ring map is comonadic. Abstractly this is effective descent of
  modules, with descent data as coalgebras for the comonad `S ⊗_R -` on `S`-modules. The module
  docstring lists the effectiveness for the module pseudofunctor as a TODO, and there is no
  concrete description of the coalgebras, no descended module as an equalizer, and nothing for
  algebras.
- Base change along flat modules preserves equalizers (`Module.Flat.eqLocus_lTensor_eq`,
  `LinearMap.tensorEqLocusEquiv`, `AlgHom.tensorEqualizerEquiv`, `RingTheory/Flat/Equalizer.lean`).
- Faithful flatness reflects exactness and bijectivity
  (`Module.FaithfullyFlat.lTensor_exact_iff_exact`,
  `lTensor_bijective_iff_bijective`).
- `CategoryTheory.Pseudofunctor.DescentData`, `IsStackFor`, `DescentDataAsCoalgebra` and the
  comparison of the latter with comonad coalgebras
  (`isEquivalence_toDescentDataAsCoalgebra_iff_isEquivalence_comonadComparison`).
  The comparison of `DescentData` with `DescentDataAsCoalgebra` is a TODO there.
- Gluing of schemes (`Scheme.GlueData`), colimits of locally directed diagrams of open
  immersions (`Scheme.IsLocallyDirected.openCover`, used by D3b instead of explicit glue data),
  locally directed open covers as colimits (`Scheme.OpenCover.isColimitCoconeOfLocallyDirected`),
  relative gluing over a locally directed cover of the base (`RelativeGluing.lean`), `Spec` of
  pushouts is a pullback (`isPullback_SpecMap_of_isPushout`, `CommRingCat.isPushout_of_isPushout`).
- Limits with affine transition maps (EGA IV 8, `AffineTransitionLimit.lean`): nonemptiness,
  quasi-compactness, descent of affineness and of morphisms into schemes locally of finite
  presentation. Not the descent of schemes of finite presentation (EGA IV 8.8.2 (ii)); the
  affine case and the descent of isomorphisms of models are staging (stage 26, C6 (P1)).
- Quasi-compact, surjective, flat morphisms are effective epimorphisms (`Sites/Fpqc.lean`); fpqc
  descent of properties of morphisms (`Morphisms/FlatDescent.lean`,
  `Morphisms/LocalFlatDescent.lean`).
- Galois theory of fields, `IsGaloisGroup G K L` (a finite group acting faithfully with fixed field
  `K`), Dedekind independence of characters (`linearIndependent_monoidHom`), Hilbert 90
  (`RepresentationTheory/Homological/GroupCohomology/Hilbert90.lean`), but no
  `L ⊗_k L ≅ ∏_{σ ∈ Gal(L/k)} L` and no Galois descent of vector spaces (Speiser's lemma); these
  are now D3a, and Galois descent of schemes is D3b.
- Not in mathlib: line bundles on schemes, ampleness, quasi-projective morphisms beyond `Proj`,
  algebraic spaces, quotients of schemes by finite groups.

### 8.1 Nodes

Sizes are lines of Lean for the missing part.

- **D1a. Effective descent of modules along flat maps (comodule form).** For an `R`-algebra `S`,
  a descent datum on an `S`-module `M` is an `S`-linear coaction `c : M → S ⊗_R M`, counital
  (`s ⊗ m ↦ sm` retracts it) and coassociative (`(id ⊗ c) ∘ c = (s ⊗ m ↦ s ⊗ 1 ⊗ m) ∘ c`). These
  are exactly the coalgebras of mathlib's comonad. The descended module is
  `M₀ = {m | c m = 1 ⊗ m}`. If `S` is flat over `R`, then `S ⊗_R M₀ ≅ M`. Proof: `c` identifies `M`
  with the split equalizer of `S ⊗ M ⇉ S ⊗ S ⊗ M`, and flat base change preserves the equalizer
  defining `M₀`. Only flatness is used. Compatible maps of descent data are the base changes of
  maps of descended modules (flat). — **staging** (stage 19): `Module.DescentDatum`,
  `DescentDatum.descent`, `DescentDatum.isBaseChange`, `DescentDatum.descentEquiv`,
  `DescentDatum.IsHom`, `DescentDatum.isHomEquiv`, and `DescentDatum.isHom_descentEquiv` (the
  isomorphism `S ⊗_R M₀ ≅ M` is one of descent data), in
  `MathlibStaging/RingTheory/Flat/FaithfullyFlat/EffectiveDescent.lean`. **Upstreamable on its
  own** (only mathlib imports).
- **D1b. Faithfully flat descent of modules.** If `S` is faithfully flat over `R`, then `N` is the
  descended module of the canonical datum `s ⊗ n ↦ s ⊗ 1 ⊗ n` on `S ⊗_R N`, i.e. the Amitsur
  complex `N → S ⊗ N ⇉ S ⊗ S ⊗ N` is exact. Proof: after `S ⊗_R -`, the map becomes the inverse of
  the isomorphism of D1a, and faithful flatness reflects bijectivity. Compatible maps
  `S ⊗ N → S ⊗ N'` are exactly the `f ⊗ id`. With D1a: `N ↦ (S ⊗_R N, can)` is an equivalence
  between `R`-modules and `S`-modules with descent data (Stacks 023N), stated unbundled. —
  **staging** (stage 19): `DescentDatum.baseChange`, `bijective_toDescentBaseChange`,
  `descentBaseChangeEquiv`, `isHomBaseChangeEquiv`. Upstreamable with D1a.
- **D1c. Algebras.** If the coaction of a datum on an `S`-algebra `T` is multiplicative and
  unital, `T₀ = M₀` is an `R`-subalgebra and `S ⊗_R T₀ ≅ T` as `S`-algebras (flat), with
  `Algebra.IsPushout R S T₀ T` for commutative `T`; `A ≅ (S ⊗_R A)₀` (faithfully flat). —
  **staging** (stage 19): `Algebra.DescentDatum`, `Algebra.DescentDatum.descent`,
  `descentEquiv`, `isHom_descentEquiv`, `isPushout`, `descentBaseChangeEquiv`. Upstreamable with
  D1a.
- **D1d. Affine schemes, comodule form.** `Spec T` with a descent datum on `T` is the base change
  of `Spec T₀` along `Spec S ⟶ Spec R` (a pullback square), for `S` flat over `R`. — **staging**
  (stage 19): `AlgebraicGeometry.isPullback_spec_descent`, in
  `MathlibStaging/AlgebraicGeometry/EffectiveDescent/Affine.lean`.
- **D1e. Comparisons (upstream quality, not on the critical path).**
  - D1a data are the coalgebras of `(extendRestrictScalarsAdj (algebraMap R S)).toComonad`, so
    that D1a and D1b reprove and make concrete `comonadicExtendScalars` (~200–400; the work is the
    bookkeeping between `ModuleCat` tensor products and `TensorProduct`).
  - Stacks form: an `S ⊗_R S`-linear isomorphism `φ : M ⊗_R S ≅ S ⊗_R M` with the cocycle
    condition on `S ⊗ S ⊗ S` corresponds to a coaction `c m = φ (m ⊗ 1)` (~400–700, mostly
    associators of triple tensor products).
  - Descent data for the pseudofunctor `Over` on affine schemes, i.e. mathlib's `DescentData` for
    the covering `Spec S ⟶ Spec R`, and `IsStackFor` for affine schemes along faithfully flat maps
    (~800–1500 including the Stacks form). This is the statement mathlib's descent library is
    aiming at, and the natural upstream target after D1a–D1c.
  - The case `N = R` of D1b is mathlib's `Algebra.IsEffective.of_faithfullyFlat`
    (`RingTheory/TensorProduct/IncludeLeftSubRight.lean`); **staging**:
    `Module.DescentDatum.isEffective` rederives it from D1b.
- **D3a. Galois descent, algebraic form.** For a finite group `G` acting on a field `L` with
  fixed field `K` (`IsGaloisGroup G K L`, e.g. `G = Gal(L/K)` for finite Galois `L/K`):
  `L ⊗_K L ≅ ∏_{g ∈ G} L`, `x ⊗ y ↦ (x · g(y))_g`; for an `L`-vector space `V` with a semilinear
  `G`-action (`SMulDistribClass G L V`), `L ⊗_K V^G ≅ V` (Speiser), with no finiteness assumption
  on `V`; `G`-equivariant `L`-linear maps are the base changes of `K`-linear maps between the
  invariants; `N ≅ (L ⊗_K N)^G` for a `K`-vector space `N`; the same for `L`-algebras with `G`
  acting by semilinear ring automorphisms (`L ⊗_K A^G ≅ A`, `Algebra.IsPushout` for commutative
  `A`). Proof: Dedekind independence (`linearIndependent_monoidHom`) gives surjectivity of
  `L ⊗_K L → ∏_G L` directly (a nonzero functional vanishing on the image would give a linear
  relation between the `g`), and bijectivity by a dimension count. A preimage `∑ aᵢ ⊗ bᵢ` of
  `(δ_{g,1})_g` gives the explicit inverse `v ↦ ∑ aᵢ ⊗ ∑_g g(bᵢ v)` of `L ⊗_K V^G → V`; this
  step only uses the surjectivity, so it holds for a finite group acting on a commutative ring
  with fixed ring `R` such that `S ⊗_R S → ∏_G S` is onto (Galois extensions of rings in the
  sense of Chase–Harrison–Rosenberg). Comodule form: a semilinear action gives a
  `Module.DescentDatum` (resp. `Algebra.DescentDatum`, so that D1d applies) whose descended module
  is `V^G` (resp. `A^G`), by transporting the canonical datum along `L ⊗_K V^G ≅ V`. Its coaction
  is `v ↦ ∑ aᵢ ⊗ vᵢ` with `g • v = ∑ g(aᵢ) vᵢ` for all `g` (the convention: apply `g ⊗ id` and
  multiply out), and this formula characterises it, since `L ⊗_K V → ∏_G V`,
  `x ⊗ v ↦ (g(x) v)_g` is bijective (for `V = L` this is `L ⊗_K L ≅ ∏_G L` composed with the flip
  of the factors). The converse construction (a descent datum gives a semilinear action
  `g • v = ∑ g(aᵢ) vᵢ`, and the two constructions are mutually inverse) is not formalised. —
  **staging** (stage 20, extended in stage 21): `FixedPoints.submodule`,
  `FixedPoints.smul_eq_of_mem_submodule`, `FixedPoints.sumSMul`, `FixedPoints.submoduleMap`,
  `FixedPoints.subalgebraMap`, `MulSemiringAction.tensorProductPi`,
  `MulSemiringAction.surjective_tensorProductPi` and `MulSemiringAction.exists_sum_smul_eq_one`
  (these two only need a faithful action), `FixedPoints.isBaseChange_of_surjective`,
  `IsGaloisGroup.bijective_tensorProductPi`, `IsGaloisGroup.tensorProductEquivPi`,
  `IsGaloisGroup.isBaseChange_fixedPoints`, `IsGaloisGroup.fixedPointsEquiv`,
  `LinearMap.equivariantSubmodule`, `IsGaloisGroup.equivariantEquiv` (a `K`-linear equivalence),
  `IsGaloisGroup.equivariantAlgEquiv` (algebra maps, via `IsGaloisGroup.liftFixedPointsAlgHom`),
  `IsGaloisGroup.fixedPoints_baseChange`, `IsGaloisGroup.fixedPointsBaseChangeEquiv`,
  `IsGaloisGroup.descentDatum`, `IsGaloisGroup.descent_descentDatum`,
  `IsGaloisGroup.smulMap_rTensor_descentDatum_coaction` (the coaction formula),
  `MulSemiringAction.tensorProductPiSMul`, `IsGaloisGroup.bijective_tensorProductPiSMul`,
  `IsGaloisGroup.descentDatum_coaction_eq_iff`, `IsGaloisGroup.fixedPointsAlgEquiv`,
  `IsGaloisGroup.fixedPointsAlgEquiv_smul`, `IsGaloisGroup.isPushout_fixedPoints`,
  `IsGaloisGroup.algebraDescentDatum`, `IsGaloisGroup.descent_algebraDescentDatum`, in
  `MathlibStaging/FieldTheory/Galois/Descent.lean` (examples in `DescentExamples.lean`, including
  the pullback square of affine schemes from D1d); transport of descent data along isomorphisms
  (`Module.DescentDatum.ofLinearEquiv`, `Algebra.DescentDatum.ofAlgEquiv`) in the D1 file.
  ~950 lines. **Upstreamable on its own** (mathlib imports plus the D1 file).
- **D3b. Galois descent of schemes with a stable affine cover.** A *semilinear action* of `G` on
  an `L`-scheme `p : X ⟶ Spec L` is a family `ρ_σ : X ⟶ X` with `ρ_σ ≫ p = p ≫ Spec σ`,
  `ρ_1 = id` and `ρ_{στ} = ρ_σ ≫ ρ_τ` (diagrammatic order; forced by
  `Spec (στ) = Spec σ ≫ Spec τ`, and it makes `σ • s = ρ_σ^* s` a left action on sections; for
  `X = Y ×_k Spec L` it is `ρ_σ = id × Spec σ`). Suppose `X` is covered by `G`-stable affine opens
  (no separatedness and no condition on intersections: see D2 for why a point of `U ∩ V` lies in
  a stable affine inside `U ∩ V`). Then:
  1. *Affine case.* For affine `X`, `G` acts on `Γ(X)` by semilinear ring automorphisms, and
     `X ≅ Spec Γ(X)^G ×_k Spec L` (D3a, D1d), with `ρ_σ ≫ (X ⟶ Spec Γ(X)^G)` the projection.
     Equivariant morphisms of affine schemes descend (`Spec` of the map of invariants), forming a
     pullback square with their descent; equivariant open immersions descend to open immersions
     (mathlib's fpqc descent of open immersions).
  2. *Gluing.* The `Spec Γ(U)^G`, for `U` running over the stable affine opens, form a locally
     directed diagram of open immersions (points: the pullback squares of 1. and, for
     `x ∈ U ∩ V`, a stable affine `x ∈ W ⊆ U ∩ V` from D2's orbit argument), so mathlib's colimit of
     locally directed diagrams glues them to a
     `k`-scheme `X₀` (no explicit `Scheme.GlueData`). `X ≅ X₀ ×_k Spec L`: both sides are
     colimits of the same diagram (`X` of its stable affine opens, `X₀ ×_k L` of the base changes
     of the pieces, which are the stable affine opens by 1.), and the isomorphism is equivariant
     for the action `id × Spec σ` on `X₀ ×_k L`.
  3. *Morphisms.* Two morphisms `a, b : Z ⟶ X` with the same image in `X₀` differ, locally on
     `Z`, by some `ρ_σ` (this is `X ×_{X₀} X ≅ ∐_G X`, from `L ⊗_k L ≅ ∏_G L`), so
     `G`-invariant morphisms out of `X` factor through the fpqc covering `X ⟶ X₀` (mathlib's
     `EffectiveEpi`), equivariant morphisms `Y ⟶ X` correspond to `k`-morphisms `Y₀ ⟶ X₀`, and
     they are the base changes of their descents; equivariant isomorphisms descend to
     isomorphisms. *Uniqueness:* `Y ×_k Spec L` (which always has a stable affine cover, by the
     preimages of affine opens of `Y`) descends to `Y`, so two `k`-forms with equivariantly
     isomorphic base changes are isomorphic.
  4. *Properties.* Every property satisfying fpqc descent descends from `X ⟶ Spec L` to
     `X₀ ⟶ Spec k`: mathlib has universally closed, universally open, universally injective,
     isomorphisms, open immersions, surjective (`Morphisms/FlatDescent.lean`), locally of finite
     type or presentation, smooth, formally unramified, étale (`Morphisms/LocalFlatDescent.lean`).
     Not in mathlib: descent of separated and proper morphisms, and of geometric integrality;
     **staging** (stage 25): separatedness
     (`descendsAlong_isSeparated_surjective_inf_flat_inf_quasicompact`,
     via `isSeparated_eq_diagonal_universallyClosed`), hence properness, and geometric
     integrality along field extensions (`GeometricallyIntegral.of_isPullback_spec`).
     Descent of closed immersions in general is still missing.
  — **staging** (stage 21, revised in stage 22): in
  `MathlibStaging/AlgebraicGeometry/EffectiveDescent/SemilinearAction.lean`,
  `AlgebraicGeometry.Scheme.SemilinearAction` (with `restrict` to stable opens, `spec`,
  `baseChange`), `Sections`, `IsEquivariant` (with `IsEquivariant.comp`, `IsEquivariant.inv`),
  `StableAffineOpens`, `HasStableAffineCover` (only: every point lies in a stable affine open;
  instances for affine `X` and for `baseChange`), `stableAffineCover` (locally directed);
  in `MathlibStaging/AlgebraicGeometry/EffectiveDescent/Galois.lean`,
  `isPullback_toAffineDescent`, `act_toAffineDescent`, `IsEquivariant.affineDescentMap`,
  `IsEquivariant.isPullback_affineDescentMap`, `descentFunctor`, `descent`, `descentι`,
  `descentToSpec`, `toDescent`, `isPullback_toDescent`, `isoBaseChange`,
  `isEquivariant_isoBaseChange_hom` (the action is `id × Spec σ`), `act_toDescent`,
  `exists_openCover_eq_comp_act`, `descDescent`, `IsEquivariant.descentMap`,
  `IsEquivariant.isPullback_descentMap`, `IsEquivariant.isIso_descentMap`,
  `IsEquivariant.descentIso`, `equivariantHomEquiv`, `descentToSpec_of_descendsAlong`,
  `descentToBaseChange`, `isIso_descentToBaseChange` (uniqueness, now unconditional),
  `isoOfIsEquivariant` (forms), the shared `surjective_flat_quasiCompact_of_isPullback`, and the
  general instance `Scheme.IsLocallyDirected.locallyDirectedOpenCover` (the open cover of a
  locally directed colimit is locally directed); examples in `GaloisExamples.lean`. ~1250 lines
  at stage 21 (plus ~250 for the D3a additions); stage 22 adds ~300 (D2, the generic lemmas and
  the items above). Descent of morphisms takes `G` in the universe of the schemes (as `Gal(L/k)`
  is). `specPiOpenCover` is mathlib's `sigmaOpenCover` up to `sigmaSpec` (kept, as pullbacks
  need the components as `Spec` of the projections); `descentFunctor` stays an `abbrev` since
  elementwise rewriting needs its objects to unfold reducibly. *Remaining (optional, not on the
  critical path, ~200–400):* packaging as an equivalence of categories, and the comparison with
  mathlib's `Pseudofunctor.DescentData`. **Upstreamable** after D3a and D1d; the generic lemmas
  below and `locallyDirectedOpenCover` can go upstream now.
- **D2. Stable affine covers from orbits and finite sets of points.** Let `G` be finite. If the
  `G`-translates of a finite set `F` of points of `X` lie in an open `V` inside an affine open `U`
  (e.g. `F` stable and `F ⊆ U`), then `F` lies in a stable affine open inside `V`, with no
  separatedness: `S = ⋂_σ ρ_σ⁻¹(V)` is a stable open containing `GF`; by prime avoidance
  (`Ideal.subset_union_prime`) a basic open `D(f)` of `U` satisfies `GF ⊆ D(f) ⊆ S`; then
  `W = ⋂_σ ρ_σ⁻¹(D(f))` is stable, contains `F`, and is affine because the `ρ_σ⁻¹(D(f))` are
  affine opens inside `S ⊆ U` and affine opens inside an affine open intersect in an affine
  open (an affine scheme is separated). Hence: if every orbit `Gx` (e.g. every finite set of
  points) lies in an affine open, `X` has a stable affine cover and D3b applies; and the
  intersection of two stable affines is covered by stable affines (used by D3b). — **staging**
  (stage 22): `PrimeSpectrum.exists_subset_basicOpen_le`
  (`MathlibStaging/RingTheory/Spectrum/Prime/Topology.lean`),
  `IsAffineOpen.exists_subset_basicOpen_le` (`.../AlgebraicGeometry/AffineScheme.lean`),
  `IsAffineOpen.inf_of_le`, `IsAffineOpen.iInf_of_le` (`.../Morphisms/Separated.lean`, the
  mathlib file where `IsAffineOpen` and separatedness meet; in `Morphisms/Affine.lean` they would
  create an import cycle upstream),
  `SemilinearAction.isStable_iInf_preimage_act`, `exists_stableAffineOpens_subset_le`,
  `exists_stableAffineOpens_mem_le`, `exists_stableAffineOpens_le_inf`,
  `HasStableAffineCover.of_exists_isAffineOpen`, `HasStableAffineCover.of_finite_subset`. For
  smooth group varieties the hypothesis (finite sets of points lie in an affine open) is D5, and
  `exists_stableAffineOpens_subset_le` is also the stable-affine step of D5 (step 4). *Optional,
  planned:* for quasi-projective `X` (a locally closed subscheme of some
  `Proj`), finite sets of points lie in an affine open by homogeneous prime avoidance: a
  homogeneous element of positive degree outside finitely many relevant primes (mathlib has
  `Ideal.subset_union_prime`, not the graded version; ~600–1000). With D3b and
  `HasStableAffineCover.of_finite_subset` this gives Galois descent of quasi-projective schemes.
- **D5. Finite sets of points of smooth group varieties lie in an affine open.** Let `A` be a
  smooth, geometrically irreducible group scheme over a field `K` (for example an abelian
  variety, or `Alb(X_L)`). Then every finite set `F` of points of `A` lies in an affine open.
  Hence (D2) *every* semilinear action of a finite group on such a group scheme over a field `L`
  has a stable affine cover, in particular the twisted actions `ρ_σ = t_{c_σ} ∘ σ_A` on `A_L`
  (`c_σ ∈ A(L)`), and D3b descends them. No condition on the action is needed: the statement is
  about `A_L` as an `L`-group scheme. Proof (as formalised):
  1. *Closed points.* `A` is Jacobson, so each point of `F` specializes to a closed point; an
     open containing the specializations contains `F`. So assume `F` consists of closed points.
  2. *Bad translates.* Fix a nonempty affine open `U ⊆ A`. For a closed `y ∈ F`, let
     `B_y ⊆ A` be the image under the projection `A ⊗ Spec κ(y) ⟶ A` of the closed set of
     points `w` with `w · y ∉ U`. The projection is finite (`κ(y)` is finite over `K`), so `B_y`
     is closed. The generic point `η` of `A` is not in `B_y`: `A ⊗ Spec κ(y)` is irreducible,
     the only point over `η` is its generic point `ξ` (`ξ` specializes to every point over `η`,
     and the fibres of a finite morphism are discrete), and right translation by `y` is a
     homeomorphism, so it fixes `ξ` and `ξ · y ↦ η ∈ U`. So `O = A ∖ ⋃_y B_y` is a nonempty
     open.
  3. *Separable points.* `O` contains a point `g` with values in a finite Galois `L/K` (density
     of points with finite separable residue fields in smooth schemes over any field: on an
     affine open, a localization is étale over `K[X₁, …, Xₙ]`; for infinite `K` its image in
     `𝔸ⁿ` contains a rational point and the residue fields above it are finite separable, for
     finite `K` every closed point works since `K` is perfect). If `g ∉ B_y`, then `g · y'` lies
     over `U` for every point `y'` of `A_L` over `y` (a point of `A ⊗ Spec κ(y)` over `(g, y)`
     is built from the residue field of `y'`).
  4. *Descent.* So the preimage `F_L` of `F` in `A_L` (finite, `A_L ⟶ A` is finite) lies in the
     affine open `t_g⁻¹(U_L)`. `F_L` is `Gal(L/K)`-stable, so D2 gives a stable affine `W ⊇ F_L`,
     and by D3b (uniqueness, `A_L` descends to `A`) the image in `A` of the descent
     `Spec Γ(W)^G` of `W` (`descentι`) is an affine open containing `F`. No descent of
     affineness along `Spec L ⟶ Spec K` and no separatedness are needed.
  Translating by `K`-points instead would need `A(K)` dense, which fails (over a number field
  `A(K)` can be finite). — **staging** (stage 23): density of separable points,
  `Algebra.Smooth.exists_isMaximal_finite_isSeparable`,
  `Algebra.Smooth.exists_isMaximal_notMem_finite_isSeparable` (dense in `Spec S`),
  `Algebra.Smooth.exists_isPrime_finite_isSeparable`,
  `Algebra.Etale.exists_isPrime_finite_isSeparable_of_mvPolynomial`, with
  `Ideal.ResidueField.finite_isSeparable_of_formallyUnramified`,
  `Ideal.ResidueField.finite_isSeparable_of_perfectField`, `Ideal.isMaximal_of_finite_residueField`,
  `Ideal.ResidueField.algEquivOfSurjectiveOnStalks`, `Algebra.finite_isSeparable_of_surjective`,
  `Localization.Away.nontrivial_of_notMem` (`MathlibStaging/RingTheory/Smooth/SeparablePoints.lean`,
  only mathlib imports, ~220 lines); `AlgebraicGeometry.Smooth.exists_fromSpec_finite_isSeparable`
  and `AlgebraicGeometry.Smooth.exists_fromSpec_isGalois`
  (`MathlibStaging/AlgebraicGeometry/SeparablePoints.lean`, ~120 lines); the descent step
  `Scheme.SemilinearAction.exists_isAffineOpen_subset_of_baseChange` (in `Galois.lean`); the
  translation argument `Over.badTranslates`, `Over.mem_of_notMem_badTranslates`,
  `Over.isClosed_badTranslates`, `Over.genericPoint_notMem_badTranslates`,
  `Over.isIso_lift_mul_fst`, `Over.isIso_lift_fst_mul`, and the results
  `Over.exists_isAffineOpen_subset_of_isClosed`, `Over.exists_isAffineOpen_subset`,
  `Over.hasStableAffineCover` (`MathlibStaging/AlgebraicGeometry/Group/AffineOpen.lean`, ~230
  lines; examples in `AffineOpenExamples.lean`). ~600 lines in total. The density of separable
  points is **upstreamable now** (mathlib imports only); the group part needs D2 and D3b.
  *Optional:* descent of `IsAffineHom` along faithfully flat (or finite étale) maps is still a
  natural upstream lemma (mathlib's `HasAffineProperty.descendsAlong_of_affineAnd` takes it as a
  hypothesis; ~300–500), but D5 no longer needs it.
- **D4. Twisting by a cocycle; the torsor `P`.** For a group scheme `A` over `k` (e.g. an
  abelian variety), a finite Galois `L/k` with group `G`, and a cocycle `c : G → A(L)`
  (`c_{στ} = c_σ · σ(c_τ)`, written multiplicatively; `G` acts on `A(L) = Hom_k(Spec L, A)`
  through `Spec L`), the twisted action `ρ_σ(a, s) = (a · c_σ(s), σ s)` on `A_L = A ⊗ Spec L`
  (right translation by `c_σ` composed with the base change of `σ`) is a semilinear action; the
  cocycle identity is exactly `ρ_{στ} = ρ_σ ≫ ρ_τ`. Right translations commute with left
  multiplication, so no commutativity of `A` is needed. If `A` is smooth and geometrically
  irreducible, the action has a stable affine cover (D5), and its descent `P_c` is the *twist*.
  Everything else is descent of morphisms along `Y ⊗ Spec L ⟶ Y` (the fpqc covering whose
  descent datum is the action of `G` on `Spec L`; D3b's `comp_eq_of_comp_toDescent_eq` for
  `Y ×_k L`, with uniqueness `isIso_descentToBaseChange`), plus the isomorphism
  `ψ : A_L ≅ P_c ⊗ Spec L`, `x ↦ (π x, s(x))`, from D3b (`isIso_lift_toDescent`):
  1. A point `p : Z ⟶ P_c` has a unique *coordinate* `b : Z ⊗ Spec L ⟶ A` with `π(b, s) = p`
     (`ψ⁻¹`), and the coordinate changes by `c` under `G`: `b(σ s) = b(s) · c_σ(s)`.
  2. The action `A ⊗ P_c ⟶ P_c` descends from `((a, p), s) ↦ π(a · b_p(s), s)` (invariant
     since left multiplication commutes with right translation); the coordinate of `a • p` is
     `a · b_p`, so the action axioms and the torsor property hold on coordinates: for points
     `p, q`, `b_p b_q⁻¹` is `G`-invariant and descends to the unique `a` with `a • q = p`. No
     products of stable affine covers and no `isIso_descentMap` are needed.
  3. `P_c` has the `L`-point `π(1, -)` and `(P_c)_L ≅ A_L` (`ψ`), equivariantly for the action
     on `Spec L` and the twisted action.
  4. For C4: for `δ : X ⊗ X ⟶ A` a cocycle and `x₀ ∈ X(L)`, `c_σ = δ(x₀, σ x₀)` is a Galois
     cocycle (cocycle identity of `δ`), `(x, s) ↦ (δ(x, x₀ s), s)` is equivariant, and its
     descent `α : X ⟶ P_c` has coordinates `b_{α x}(s) = δ(x, x₀ s)`, so `α x - α y = δ(x, y)`.
     With C3 this gives TB2. Since `α x₀` is the point `π(1, -)` (its coordinate is
     `δ(x₀, x₀) = 1`), `P_c` represents, with the convention `[P] = [σ ↦ σp - p]`, the class of
     `σ ↦ δ(σx₀, x₀) = -c_σ`, i.e. `-[c]`, the class `σ ↦ δ(σx, x)` of §7B.
  — **staging** (stage 24), in `MathlibStaging/AlgebraicGeometry/Group/Twist.lean`:
  `Over.specOver`, `Over.galoisAct`, `Over.galoisDesc`, `Over.fst_galoisDesc` (descent along
  `Y ⊗ Spec L ⟶ Y`), `Over.IsGaloisCocycle`, `Over.twistHom`, `Over.twistAction`, its
  `HasStableAffineCover` instance (via `Over.hasStableAffineCover`), `Over.twist`, `Over.twistπ`,
  `Over.whiskerLeft_galoisAct_inv`, `Over.twistPullbackIso`, `Over.twistCoord`,
  `Over.eq_twistCoord_iff`, `Over.twistCoord_injective`, `Over.whiskerLeft_galoisAct_twistCoord`,
  `Over.twistSMul`, `Over.twist.instModObj`, `Over.twistCoord_smul`, `Over.twist.isTorsor`,
  `Over.twistPoint`, `Over.twistLift`, and for cocycles `Over.pointCocycle`,
  `Over.IsCocycle.isGaloisCocycle_pointCocycle`, `Over.IsCocycle.torsorMap`,
  `Over.IsCocycle.torsorDiffHom_torsorMap`; examples in `TwistExamples.lean` (coboundaries are
  cocycles, the twist is smooth). ~480 lines. Independent of the Albanese project except for
  the last four declarations, which only use `Over.IsCocycle` and torsors (C1).
  - *Projectivity of abelian varieties* (theorem of the cube, a symmetric ample line bundle;
    then `A_L` is quasi-projective and the second half of D2 applies) would also work, but costs
    ~3000–6000 (mathlib has no line bundles on schemes, no `Pic`, no ampleness) and is not needed.
    It is not available from the construction either: the stage-18 abelian varieties are
    abelian subvarieties generated inside a given abelian variety.
  - *Curves.* No curve-specific route is cheaper. `P = Pic¹(C)` needs the representability of the
    Picard functor, much more than D5. A `k`-rational divisor `D` of degree `d` (for example a
    closed point of degree `d`) only gives `x ↦ [d·x − D]` into `J`, i.e. the Albanese map
    composed with `[d]`: it shows that the torsor class is killed by `d`, but does not
    construct `P`. With D5 a special route for curves is unnecessary.

- **D6. Galois descent of group schemes and abelian varieties.** Let `A` be a group scheme over
  `L` with a semilinear action `ρ` of `G = Gal(L/k)` *by homomorphisms* (the multiplication
  `A ⊗ A ⟶ A` is equivariant for the diagonal action, `Over.IsHomAction`) and a stable affine
  cover. Then:
  1. *Points.* A point `p : Z ⟶ A₀` of the descent, for `Z` over `k`, is the same as an
     equivariant point `Z_L ⟶ A` (its *coordinate*, the unique lift of `Z_L ⟶ Z ⟶ A₀` through
     `A ⟶ A₀`; existence by descent of morphisms along `Z ⊗ Spec L ⟶ Z`). The equivariant points
     are the fixed points of the group endomorphisms `c ↦ σ ∘ c ∘ σ⁻¹` of `Hom(Z_L, A)`, hence a
     subgroup, naturally in `Z`.
  2. *Group law.* So the presheaf of points of `A₀` is a presheaf of groups, and mathlib's
     `GrpObj.ofRepresentableBy` gives `A₀` a group structure, with coordinates multiplicative.
     The coordinate of `𝟙 A₀` is the isomorphism `(A₀)_L ≅ A`, a homomorphism (checked on the
     universal pair of points). No products of descents are needed.
  3. *Abelian varieties.* Properness and geometric integrality descend along `Spec L ⟶ Spec k`:
     universally closed and locally of finite type are fpqc-local (mathlib), separatedness is
     too since `f` is separated iff its diagonal (always an immersion) is universally closed,
     and geometric integrality descends along any field extension: for a field `Ω` over `k`,
     `X_Ω` is the image of the integral `X_M` (`M` a residue field of `Ω ⊗_k L`) under a flat
     surjective morphism, and integrality descends along flat surjective morphisms (flat local
     maps of stalks are injective).
  — **staging** (stage 25): `Over.IsHomAction`, `Scheme.SemilinearAction.overDescent`,
  `Scheme.SemilinearAction.coord`, `eq_coord_iff`, `coord_injective`, `coord_comp`, `ofCoord`,
  `coord_ofCoord`, `pointsEquiv`, `conj`, `equivariantPoints`, `pointsFunctor`,
  `pointsRepresentableBy`, `instGrpObjOverDescent`, `coord_mul`, `coord_one`, `baseChangeIso`
  (with its `IsMonHom` instance), `isAbelianVariety_overDescent`
  (`MathlibStaging/AlgebraicGeometry/Group/GaloisDescent.lean`, examples in
  `GaloisDescentExamples.lean`); `Scheme.SemilinearAction.prod` (diagonal action,
  `EffectiveDescent/SemilinearAction.lean`); `isSeparated_eq_diagonal_universallyClosed`,
  `descendsAlong_isSeparated_surjective_inf_flat_inf_quasicompact` (mirror
  `Morphisms/FlatDescent.lean`); `Flat.injective_stalkMap`, `isReduced_of_flat_of_surjective`,
  `isIntegral_of_flat_of_surjective` (mirror `Morphisms/Flat.lean`);
  `GeometricallyIntegral.of_isPullback_spec` (mirror `Geometrically/Integral.lean`). ~400 lines.
  The morphism-property results in `Morphisms/Flat.lean` and `Morphisms/FlatDescent.lean` are
  **upstreamable now** (mathlib imports only); `GeometricallyIntegral.of_isPullback_spec` is not
  yet, since the mirror `Geometrically/Integral.lean` imports the staging mirrors
  `Geometrically/Irreducible.lean` and `Geometrically/Reduced.lean`, which go first.

### 8.2 Order and upstreaming

1. D1a–D1d (done, ~540 lines including examples). D1a–D1c are self-contained and depend on
   mathlib only; they are the most valuable piece for mathlib, together with D1e, which connects
   them with `comonadicExtendScalars` and `Pseudofunctor.DescentData`.
2. D3a (stage 20, ~950 lines with the stage-21 additions: linear and algebra versions of the
   descent of equivariant maps, the coaction formula), upstreamable on its own.
3. D3b (stage 21, done, ~1250 lines; revised in stage 22): affine case, gluing of the descents
   of the stable affine opens, descent of equivariant morphisms (an equivalence with morphisms of
   the descents) and isomorphisms, descent of the properties mathlib knows to satisfy fpqc
   descent, equivariance of `X ≅ X₀ ×_k L`, uniqueness (the descent of `Y ×_k L` is `Y`, for
   every `Y`) and forms (equivariantly isomorphic base changes give isomorphic `k`-schemes).
   The only hypothesis is a stable affine cover. Only the optional packaging as an equivalence
   of categories remains.
   With D3b, C6 needs Galois descent of `Alb(X_L)` with the descent datum from the uniqueness of
   the Albanese variety (L12) and the Galois action on `X_L`; `Alb(X_L)` satisfies the hypothesis
   of D2 by D5, as `A_L` does (done in stage 25, with D6).
4. D2's reduction (stage 22, done, ~300 lines with the D3b revisions): stable affine opens
   through finite sets of points of an affine open, by prime avoidance and without
   separatedness; `HasStableAffineCover` from orbits or finite sets of points in affine opens.
5. D5 (stage 23, done, ~600 lines): density of points with finite separable residue fields in
   smooth schemes (upstreamable now), the translation argument by such points, and the descent
   of the affine open via D2 and D3b.
6. D4 (stage 24, done, ~480 lines): the twisted action is a semilinear action, its descent is
   the twist `P`, and the action `A ⊗ P ⟶ P`, the torsor property and `α : X ⟶ P` all come from
   descent of morphisms along `Y ⊗ Spec L ⟶ Y` together with the coordinates of points of `P`
   over `L`. This replaced the planned route through products of stable affine covers and
   `IsEquivariant.isIso_descentMap`, which is not needed.

7. D6 (stage 25, done, ~400 lines): Galois descent of group schemes and abelian varieties.

C4 is done, and so is C6 for finite Galois extensions (stage 25, ~600 lines on top of D6). Every
node except the cocycle part of D4 is independent of the Albanese project. Optional, not on the
critical path:
homogeneous prime avoidance and finite sets of points in affine opens of quasi-projective
schemes (the second half of D2, ~600–1000, for Galois descent of general quasi-projective
schemes), and projectivity of abelian varieties (~3000–6000).
