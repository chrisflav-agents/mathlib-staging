/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Hurwitz.OrbitCertificate
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.Subgroup.Center

/-!
# Certificates for Lewis's conjecture by stabilizer chains

This file provides a fourth Boolean checker for Lewis's conjecture (`Hurwitz.LewisConjecture`),
proved correct once, for groups in which the orbits of the invariants of the normal forms are too
large to be listed (as `Hurwitz.OrbitCertificate` does). It is meant for Weyl groups acting on
their roots (it is used for the Coxeter group E₇, of order 2903040, whose normal forms have
31460203 conjugates).

The certificate (`Hurwitz.ChainCertificate.Data`) extends a certificate `orb` of
`Hurwitz.OrbitCertificate` (the tables of `T`, the subgroups, the representatives with their
stabilizer generators, and the table of braid words, checked as there) by the following data on
the points `Fin d` of the permutation representation `φ` (the *roots*):

* an invariant relation `val` on the points (the inner product of roots), with the masks
  `rm v y` of the points `z` with `val z y = v`; invariance under the simple generators is
  checked, hence under every element;
* for each point `z` the index `rf z` of an element of `T` (the reflection along the root), with
  `ρ (rf (g • z)) = g * ρ (rf z) * g⁻¹` (checked on the simple generators);
* the roots `sroots` of the simple generators, and words `rwords` taking the first of them to
  every point (`T` acts transitively on the points).

For a representative `w` with invariants `x = (p, H, O)` (product, generated subgroup, set of
elements of `T` in the classes with an odd number of entries), the *colour* of a point `z` is
`(ρ (rf z) ∈ H, ρ (rf z) ∈ O, (val z (p^k z))_{k < K})`, refined by the sums of a hash of
`(colour y, val z y)` over all points `y`. An element `g` with `g • x = x'` maps points to points
of the same colour, and if `g` maps `b` to `y`, then `g z` satisfies
`val (g z) (p'^k y) = val z (p^k b)` for all `k` (`Hurwitz.ChainCertificate.Data.cmask`).

The stabilizer of `x` is then bounded level by level (a *stabilizer chain*, as in the
Schreier–Sims algorithm, with these invariants in place of the orbits): for a list of base
points `b₀, b₁, …`, every candidate for the image of `bᵢ` under an element of the stabilizer
fixing `b₀, …, bᵢ₋₁` is either the image of `bᵢ` under a product of stabilizer generators
fixing `b₀, …, bᵢ₋₁` (these generators lie in `E = {a | conj a w ∼ₕ w}`), or excluded by a
*dead* subtree: a search, branching on the images of further points, in which every leaf has a
point without candidates. At the end, the simple roots have no other candidates, so an element
of the stabilizer fixing the base centralizes the simple generators; it is central, fixes a
point, hence fixes every point and is `1`. Hence the stabilizer of `x` is `E`
(`Hurwitz.ChainCertificate.Data.stabilizer_sub`), without listing the orbit of `x`.

Distinct representatives must have distinct *fingerprints*, the sums of a hash of the refined
colours over all points, which are invariant under conjugation
(`Hurwitz.ChainCertificate.Data.fingerprint_smul`); so no two representatives have conjugate
invariants.
-/

@[expose] public section

namespace Hurwitz.ChainCertificate

open Hurwitz.Certificate Hurwitz.Certificate.Tables Hurwitz.OrbitCertificate

/-- The chain certificate of a representative. -/
structure Chain where
  /-- The branching order of the points; its first `levels.length` entries are the base
  points. -/
  ord : List ℕ
  /-- For each level `i` and each candidate (in increasing order) for the image of the base
  point `ord[i]` under an element of the stabilizer fixing the earlier base points: either
  `(c, [])`, with `c` a word in the stabilizer generators (base `64`, digits `index + 1`) whose
  product maps the base point to the candidate and fixes the earlier base points, or `(0, hs)`
  with the hints `hs` of a dead subtree (see `Hurwitz.ChainCertificate.Data.dead`). -/
  levels : List (List (ℕ × List ℕ))
  /-- The fingerprint of the invariants of the representative. -/
  fp : ℕ
  deriving Inhabited

/-- The data of a certificate by stabilizer chains, see the module docstring. -/
structure Data where
  /-- The certificate for the tables, subgroups, representatives and braid words. -/
  orb : OrbitCertificate.Data
  /-- The number of values of `val`. -/
  nv : ℕ
  /-- An invariant relation on the points, with values `< nv`. -/
  val : ℕ → ℕ → ℕ
  /-- `rm v y` is the mask of the points `z` with `val z y = v`. -/
  rm : ℕ → ℕ → ℕ
  /-- The index of an element of `T` for each point. -/
  rf : ℕ → ℕ
  /-- The points of the simple generators `orb.simple` (in the same order). -/
  sroots : List ℕ
  /-- For every point `y < d`, a word in `T` (base `64`) taking `sroots.head` to `y`. -/
  rwords : List ℕ
  /-- The number of powers of the products in the colours and relations. -/
  K : ℕ
  /-- The fuel of the dead subtrees. -/
  dfuel : ℕ
  /-- The chain certificates of the representatives. -/
  chains : List Chain

namespace Data

variable (D : Data)

/-- The chain certificate of the representative with index `i`. -/
def chain (i : ℕ) : Chain := D.chains.getD i default

/-- The points `y, p y, …, p^(k-1) y` for the permutation `p` with code `c`. -/
def porb (c : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, y => y :: porb c k (D.orb.pval c y)

/-- The multiplier of `mix`. -/
def mixMul : ℕ := 11400714819323198485

/-- The increment of `mix`. -/
def mixAdd : ℕ := 7046029254386353131

/-- The modulus of `mix` (the largest prime below `2 ^ 64`). -/
def mixMod : ℕ := 18446744073709551557

/-- A hash of natural numbers. -/
def mix (a : ℕ) : ℕ := (a * mixMul + mixAdd) % mixMod

/-- The colour of the point `z` for a representative with subgroup mask `m`, odd mask `o` and
product code `c`: membership of `rf z` in the subgroup and in the odd classes, and the values of
`val z (p^k z)` for `k < K`. -/
def col (m o c z : ℕ) : ℕ :=
  (if m.testBit (D.rf z) then 1 else 0) + 2 * (if o.testBit (D.rf z) then 1 else 0) +
    4 * (D.porb c D.K z).foldr (fun y acc => D.val z y + D.nv * acc) 0

/-- The colours of the points `0, …, d - 1`. -/
def cols (m o c : ℕ) : List ℕ := (List.range D.orb.d).map (D.col m o c)

/-- The refinement of the colour of `z` with the hash `h`: the sum over all points `y` of the hash
of the colour of `y` and `val z y`, given the list `cs` of colours. -/
def refine (h : ℕ → ℕ) (cs : List ℕ) (z : ℕ) : ℕ :=
  (cs.zipIdx.map fun e => h (e.1 * D.nv + D.val z e.2)).sum

/-- The refined colours of the points `0, …, d - 1`, with the hash `h`. -/
def cols2With (h : ℕ → ℕ) (m o c : ℕ) : List (ℕ × ℕ) :=
  let cs := D.cols m o c
  cs.zipIdx.map fun e => (e.1, D.refine h cs e.2)

/-- The refined colours of the points `0, …, d - 1`. -/
def cols2 (m o c : ℕ) : List (ℕ × ℕ) := D.cols2With mix m o c

/-- The fingerprint with the hash `h`: the sum of the hashes of the refined colours. -/
def fingerprintWith (h : ℕ → ℕ) (cs2 : List (ℕ × ℕ)) : ℕ := (cs2.map fun e => h (h e.1 + e.2)).sum

/-- The fingerprint: the sum of a hash of the refined colours. -/
def fingerprint (cs2 : List (ℕ × ℕ)) : ℕ := fingerprintWith mix cs2

/-- The mask of the points with the same refined colour as `z`. -/
def colMask (cs2 : List (ℕ × ℕ)) (z : ℕ) : ℕ :=
  let cz := cs2.getD z (0, 0)
  bitsOf ((cs2.zipIdx.filter fun e => e.1 == cz).map (·.2))

/-- The mask of the candidates for the image of the point `b` under an element mapping the
points `bⱼ` to `yⱼ` for the pairs `(bⱼ, yⱼ)` of `π`. -/
def cmask (cs2 : List (ℕ × ℕ)) (c : ℕ) (π : List (ℕ × ℕ)) (b : ℕ) : ℕ :=
  π.foldl (fun acc e => ((D.porb c D.K e.1).zip (D.porb c D.K e.2)).foldl
    (fun acc f => acc &&& D.rm (D.val b f.1) f.2) acc) (colMask cs2 b)

/-- The points of a mask. -/
def candList (m : ℕ) : List ℕ := (List.range D.orb.d).filter m.testBit

/-- The check of a dead subtree at the node `π` with the branching order `ord` and the hints
`hs`, returning the remaining hints: a hint `0` branches on the candidates of the head of `ord`;
a hint `r + 1` says that the point `r` has no candidate. -/
def dead (cs2 : List (ℕ × ℕ)) (c : ℕ) : ℕ → List (ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => none
  | f + 1, π, ord, h :: hs =>
    if h = 0 then
      match ord with
      | [] => none
      | b :: ord' => (D.candList (D.cmask cs2 c π b)).foldl
          (fun acc z => acc.bind fun hs => dead cs2 c f (π ++ [(b, z)]) ord' hs) (some hs)
    else if h - 1 < D.orb.d ∧ D.cmask cs2 c π (h - 1) = 0 then some hs else none

/-- The word in `T` of a word in the generators of the representative `r` (base `64`). -/
def expandW (r : Rep) (c : ℕ) : List ℕ :=
  (OrbitCertificate.Data.decode 64 32 c).flatMap fun i => (r.gens.getD i ([], 0)).1

/-- The check of a candidate `z` for the image of the base point `b` at a node with the fixed
points `fixed`: a word in the generators mapping `b` to `z` and fixing `fixed`, or a dead
subtree. -/
def checkCand (r : Rep) (cs2 : List (ℕ × ℕ)) (fixed ord : List ℕ) (b z : ℕ)
    (e : ℕ × List ℕ) : Bool :=
  if e.2 = [] then
    let u := expandW r e.1
    (OrbitCertificate.Data.decode 64 32 e.1).all (decide <| · < r.gens.length) && u.all (decide <| · < D.orb.n) &&
      fixed.all (fun b' => D.orb.applyU u b' == b') && D.orb.applyU u b == z
  else D.dead cs2 r.pcode D.dfuel (fixed.map (fun b' => (b', b')) ++ [(b, z)]) ord e.2 == some []

/-- The check of the level `i` of the chain `ch` of the representative `r`. -/
def checkLevel (r : Rep) (cs2 : List (ℕ × ℕ)) (ch : Chain) (i : ℕ) (lev : List (ℕ × List ℕ)) :
    Bool :=
  let fixed := ch.ord.take i
  let b := ch.ord.getD i 0
  let cl := D.candList (D.cmask cs2 r.pcode (fixed.map fun b' => (b', b')) b)
  cl.length == lev.length && (cl.zip lev).all fun e =>
    D.checkCand r cs2 fixed (ch.ord.drop (i + 1)) b e.1 e.2

/-- The check of the chain `ch` of the representative `r`: the base points are points, every
level is correct, and after the last level, the simple roots have no other candidates. -/
def checkChain (r : Rep) (cs2 : List (ℕ × ℕ)) (ch : Chain) : Bool :=
  let fixed := ch.ord.take ch.levels.length
  ch.ord.all (decide <| · < D.orb.d) && decide (ch.levels.length ≤ ch.ord.length) &&
    (ch.levels.zipIdx.all fun e => D.checkLevel r cs2 ch e.2 e.1) &&
    D.sroots.all fun s =>
      D.cmask cs2 r.pcode (fixed.map fun b' => (b', b')) s == 2 ^ s

/-- The check of the representative with index `i`: the checks of
`Hurwitz.OrbitCertificate.Data.checkRep` for the normal form and the stabilizer generators, the
fingerprint, and either the generators contain `simple` or the chain is correct. -/
def checkRep (i : ℕ) : Bool :=
  let r := D.orb.rep i
  let s := D.orb.sub r.sub
  let ch := D.chain i
  let cs2 := D.cols2 s.mask (bitsOf r.odd) r.pcode
  decide (r.sub < D.orb.subs.length) && r.w.all (s.mask.testBit ·) &&
    Tables.subset s.mask (D.orb.tables.orbit r.w (bitsOf r.w)) &&
    bitsOf r.odd == OrbitCertificate.Data.parMask s.cls r.w &&
    (List.range D.orb.d).all (fun y => D.orb.pval r.pcode y == D.orb.applyU r.w y) &&
    r.gens.all (D.orb.checkGen r.w) && ch.fp == fingerprint cs2 &&
    ((D.orb.simple.all fun k => r.gens.any (·.1 == [k])) || D.checkChain r cs2 ch)

/-- The checks of the representatives with indices in `[lo, lo + len)`. -/
def checkReps (lo len : ℕ) : Bool := (List.range' lo len).all D.checkRep

/-- The global checks: the relation `val` and the points `rf` are invariant under the simple
generators, the masks `rm` describe `val`, the simple roots are points of the simple
generators, the words `rwords` take the first of them to every point, the fingerprints of the
representatives are strictly increasing and `[]` is a representative. -/
def checkGlobal : Bool :=
  let d := D.orb.d
  D.orb.simple.all (fun s => (List.range d).all fun y => (List.range d).all fun z =>
      D.val (D.orb.rp s z) (D.orb.rp s y) == D.val z y) &&
    (List.range d).all (fun y => (List.range D.nv).all fun v => (List.range d).all fun z =>
      (D.rm v y).testBit z == (D.val z y == v)) &&
    (List.range d).all (fun y => (List.range d).all fun z => decide (D.val z y < D.nv)) &&
    (List.range d).all (fun z => decide (D.rf z < D.orb.n) &&
      D.orb.simple.all fun s => D.rf (D.orb.rp s z) == D.orb.cj s (D.rf z)) &&
    D.sroots.length == D.orb.simple.length && !D.sroots.isEmpty &&
    (D.orb.simple.zip D.sroots).all (fun e => decide (e.2 < d) && D.rf e.2 == e.1) &&
    D.rwords.length == d &&
    (D.rwords.zipIdx.all fun e =>
      (OrbitCertificate.Data.word e.1).all (decide <| · < D.orb.n) && D.orb.applyU (OrbitCertificate.Data.word e.1) (D.sroots.headD 0) == e.2) &&
    decide (0 < d) && decide (D.chains.length = D.orb.reps.length) &&
    OrbitCertificate.Data.increasing (D.chains.map (·.fp)) && D.orb.reps.any (·.w == [])

end Data

/-! ### Soundness of the checker -/

namespace Data

variable {D : Data}

/-! #### Lists -/

theorem zip_self {α : Type*} : ∀ l : List α, l.zip l = l.map fun y => (y, y)
  | [] => rfl
  | a :: l => by simp [zip_self l]

theorem zipIdx_map_range {α : Type*} (f : ℕ → α) (d : ℕ) :
    ((List.range d).map f).zipIdx = (List.range d).map fun y => (f y, y) := by
  rw [List.zipIdx_eq_zip_range', List.length_map, List.length_range, ← List.range_eq_range',
    List.zip_map_left, zip_self, List.map_map]
  rfl

theorem testBit_foldl_and {α : Type*} (M : α → ℕ) (l : List α) (init z : ℕ) :
    (l.foldl (fun acc f => acc &&& M f) init).testBit z = true ↔
      init.testBit z = true ∧ ∀ f ∈ l, (M f).testBit z = true := by
  induction l generalizing init with
  | nil => simp
  | cons f l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_and, Bool.and_eq_true]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

theorem foldl_bind_eq_some {α : Type*} (F : α → List ℕ → Option (List ℕ)) :
    ∀ (l : List α) (hs rest : List ℕ),
      l.foldl (fun acc z => acc.bind (F z)) (some hs) = some rest →
      ∀ z ∈ l, ∃ h₁ h₂, F z h₁ = some h₂
  | [], _, _, _, z, hz => absurd hz List.not_mem_nil
  | a :: l, hs, rest, h, z, hz => by
    rw [List.foldl_cons, Option.bind_some] at h
    rcases h' : F a hs with _ | hs'
    · rw [h'] at h
      have : ∀ l : List α, l.foldl (fun acc z => acc.bind (F z)) none = none := by
        intro l
        induction l with
        | nil => rfl
        | cons b l ih => simpa using ih
      rw [this] at h
      exact absurd h (by simp)
    · rw [h'] at h
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨hs, hs', h'⟩
      · exact foldl_bind_eq_some F l hs' rest h z hz

theorem sum_range_perm (d : ℕ) (σ : ℕ → ℕ) (hσ : ∀ y < d, σ y < d)
    (hinj : ∀ y < d, ∀ y' < d, σ y = σ y' → y = y') (F : ℕ → ℕ) :
    ((List.range d).map (F ∘ σ)).sum = ((List.range d).map F).sum := by
  rw [← List.map_map]
  refine List.Perm.sum_eq (List.Perm.map _ ?_)
  have hnd : ((List.range d).map σ).Nodup :=
    List.Nodup.map_on (fun a ha b hb h => hinj a (by simpa using ha) b (by simpa using hb) h)
      List.nodup_range
  refine (List.subperm_of_subset hnd fun y hy => ?_).perm_of_length_le (by simp)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
  exact List.mem_range.2 (hσ a (List.mem_range.1 ha))

/-! #### The global checks -/

variable (D) in
/-- The facts extracted from `checkGlobal`. -/
structure GlobalOK : Prop where
  val_simple : ∀ s ∈ D.orb.simple, ∀ y < D.orb.d, ∀ z < D.orb.d,
    D.val (D.orb.rp s z) (D.orb.rp s y) = D.val z y
  rm_iff : ∀ y < D.orb.d, ∀ v < D.nv, ∀ z < D.orb.d, (D.rm v y).testBit z = (D.val z y == v)
  val_lt : ∀ y < D.orb.d, ∀ z < D.orb.d, D.val z y < D.nv
  rf_lt : ∀ z < D.orb.d, D.rf z < D.orb.n
  rf_simple : ∀ z < D.orb.d, ∀ s ∈ D.orb.simple, D.rf (D.orb.rp s z) = D.orb.cj s (D.rf z)
  sroots_len : D.sroots.length = D.orb.simple.length
  sroots_ne : D.sroots ≠ []
  sroots : ∀ e ∈ D.orb.simple.zip D.sroots, e.2 < D.orb.d ∧ D.rf e.2 = e.1
  rwords_len : D.rwords.length = D.orb.d
  rwords : ∀ e ∈ D.rwords.zipIdx, (∀ k ∈ OrbitCertificate.Data.word e.1, k < D.orb.n) ∧
    D.orb.applyU (OrbitCertificate.Data.word e.1) (D.sroots.headD 0) = e.2
  d_pos : 0 < D.orb.d
  chains_len : D.chains.length = D.orb.reps.length
  fp_inc : OrbitCertificate.Data.increasing (D.chains.map (·.fp)) = true
  nil_mem : ∃ r ∈ D.orb.reps, r.w = []

theorem globalOK_of_check (h : D.checkGlobal = true) : D.GlobalOK := by
  simp only [checkGlobal, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  refine ⟨h1, fun y hy v hv z hz => ?_, h3, fun z hz => (h4 z hz).1,
    fun z hz s hs => (h4 z hz).2 s hs, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  have := h2 y hy v hv z hz
  rw [Bool.eq_iff_iff] at this ⊢
  simpa using this

/-! #### Invariance under the group -/

variable {G : Type*} [Group G] {ρ : ℕ → G} {φ : G →* Equiv.Perm (Fin D.orb.d)}

local notation "pv" => OrbitCertificate.Data.pv D.orb φ

variable (hM : D.orb.IsModel ρ φ) (hg : D.GlobalOK)
include hM hg

omit hg in
/-- An induction principle over the group, generated by the simple generators. -/
theorem induction_simple {P : G → Prop} (one : P 1)
    (mul : ∀ s ∈ D.orb.simple, ∀ g, P g → P (ρ s * g)) (g : G) : P g := by
  have hg' : g ∈ Subgroup.closure (ρ '' {k | k ∈ D.orb.simple}) := by
    rw [hM.closure_simple]
    exact Subgroup.mem_top g
  induction hg' using Subgroup.closure_induction_left with
  | one => exact one
  | mul_left x hx y _ ih =>
    obtain ⟨s, hs, rfl⟩ := hx
    exact mul s hs y ih
  | inv_mul_left x hx y _ ih =>
    obtain ⟨s, hs, rfl⟩ := hx
    rw [OrbitCertificate.Data.inv_ρ hM]
    exact mul s hs y ih

omit hg in
theorem rp_simple {s : ℕ} (hs : s ∈ D.orb.simple) (g : G) {y : ℕ} (hy : y < D.orb.d) :
    pv (ρ s * g) y = D.orb.rp s (pv g y) := by
  rw [OrbitCertificate.Data.pv_mul _ _ hy,
    OrbitCertificate.Data.rp_eq_pv hM (hM.simple_lt s hs) (OrbitCertificate.Data.pv_lt hy)]

/-- `val` is invariant under the group. -/
theorem val_pv (g : G) {y z : ℕ} (hy : y < D.orb.d) (hz : z < D.orb.d) :
    D.val (pv g z) (pv g y) = D.val z y := by
  refine induction_simple hM (P := fun g => ∀ y < D.orb.d, ∀ z < D.orb.d,
    D.val (pv g z) (pv g y) = D.val z y) ?_ ?_ g y hy z hz
  · intro y _ z _
    rw [OrbitCertificate.Data.pv_one, OrbitCertificate.Data.pv_one]
  · intro s hs g ih y hy z hz
    rw [rp_simple hM hs g hy, rp_simple hM hs g hz,
      hg.val_simple s hs _ (OrbitCertificate.Data.pv_lt hy) _ (OrbitCertificate.Data.pv_lt hz),
      ih y hy z hz]

/-- The elements of `T` of the points are equivariant. -/
theorem rf_pv (g : G) {z : ℕ} (hz : z < D.orb.d) :
    ρ (D.rf (pv g z)) = g * ρ (D.rf z) * g⁻¹ := by
  refine induction_simple hM (P := fun g => ∀ z < D.orb.d,
    ρ (D.rf (pv g z)) = g * ρ (D.rf z) * g⁻¹) ?_ ?_ g z hz
  · intro z _
    rw [OrbitCertificate.Data.pv_one]
    group
  · intro s hs g ih z hz
    have hz' := OrbitCertificate.Data.pv_lt (φ := φ) (g := g) hz
    rw [rp_simple hM hs g hz, hg.rf_simple _ hz' s hs,
      hM.ρ_cj s (hM.simple_lt s hs) _ (hg.rf_lt _ hz'), ih z hz]
    group

omit hM hg in
theorem pv_injOn (g : G) {y y' : ℕ} (hy : y < D.orb.d) (hy' : y' < D.orb.d)
    (h : pv g y = pv g y') : y = y' := by
  simp only [OrbitCertificate.Data.pv, hy, hy', dite_true] at h
  exact congrArg Fin.val ((φ g).injective (Fin.ext h))

/-! #### Colours -/

variable (D ρ φ) in
/-- The data of a representative (subgroup mask `m`, odd mask `o`, product code `c`) describe
the invariants `x`. -/
structure RepSpec (x : Invt G) (m o c : ℕ) : Prop where
  mask : ∀ k < D.orb.n, m.testBit k = true ↔ ρ k ∈ x.sub
  odd : ∀ k < D.orb.n, o.testBit k = true ↔ ρ k ∈ x.odd
  prod : ∀ y < D.orb.d, D.orb.pval c y = pv x.prod y

omit hM hg in
theorem zip_map_self {α : Type*} (σ : α → α) :
    ∀ {l : List α} {f : α × α}, f ∈ l.zip (l.map σ) → f.1 ∈ l ∧ f.2 = σ f.1
  | [], _, hf => absurd hf (by simp)
  | a :: l, f, hf => by
    rw [List.map_cons, List.zip_cons_cons, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact ⟨List.mem_cons_self, rfl⟩
    · obtain ⟨h1, h2⟩ := zip_map_self σ hf
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

omit hM hg in
theorem porb_lt {x : Invt G} {m o c : ℕ} (hx : RepSpec D ρ φ x m o c) :
    ∀ (K : ℕ) {a : ℕ}, a < D.orb.d → ∀ y ∈ D.porb c K a, y < D.orb.d
  | 0, _, _, y, hy => absurd hy (by simp [porb])
  | K + 1, a, ha, y, hy => by
    rw [porb, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ha
    · refine porb_lt hx K ?_ y hy
      rw [hx.prod a ha]
      exact OrbitCertificate.Data.pv_lt ha

omit hM hg in
theorem porb_pv {x : Invt G} {m o c m' o' c' : ℕ} (hx : RepSpec D ρ φ x m o c) (g : G)
    (hx' : RepSpec D ρ φ (g • x) m' o' c') :
    ∀ (K : ℕ) {a : ℕ}, a < D.orb.d → D.porb c' K (pv g a) = (D.porb c K a).map (pv g)
  | 0, _, _ => rfl
  | K + 1, a, ha => by
    have hpa : D.orb.pval c a < D.orb.d := by
      rw [hx.prod a ha]
      exact OrbitCertificate.Data.pv_lt ha
    rw [porb, porb, List.map_cons, ← porb_pv hx g hx' K hpa]
    congr 2
    rw [hx'.prod _ (OrbitCertificate.Data.pv_lt ha), hx.prod a ha, smul_prod,
      ← OrbitCertificate.Data.pv_mul _ _ ha, ← OrbitCertificate.Data.pv_mul _ _ ha]
    group

omit hM hg in
theorem mem_smul_sub_iff (g : G) (x : Invt G) (y : G) :
    g * y * g⁻¹ ∈ (g • x).sub ↔ y ∈ x.sub := by
  rw [← SetLike.mem_coe, coe_smul_sub]
  constructor
  · rintro ⟨z, hz, e⟩
    have : z = y := by simpa using e
    exact this ▸ hz
  · exact fun h => ⟨y, h, rfl⟩

omit hM hg in
theorem mem_smul_odd_iff (g : G) (x : Invt G) (y : G) :
    g * y * g⁻¹ ∈ (g • x).odd ↔ y ∈ x.odd := by
  rw [smul_odd]
  constructor
  · rintro ⟨z, hz, e⟩
    have : z = y := by simpa using e
    exact this ▸ hz
  · exact fun h => ⟨y, h, rfl⟩

/-- Colours are invariant. -/
theorem col_pv {x : Invt G} {m o c m' o' c' : ℕ} (hx : RepSpec D ρ φ x m o c) (g : G)
    (hx' : RepSpec D ρ φ (g • x) m' o' c') {z : ℕ} (hz : z < D.orb.d) :
    D.col m' o' c' (pv g z) = D.col m o c z := by
  have hz' := OrbitCertificate.Data.pv_lt (φ := φ) (g := g) hz
  have hm : m'.testBit (D.rf (pv g z)) = m.testBit (D.rf z) := by
    rw [Bool.eq_iff_iff, hx'.mask _ (hg.rf_lt _ hz'), hx.mask _ (hg.rf_lt _ hz), rf_pv hM hg g hz,
      mem_smul_sub_iff]
  have ho : o'.testBit (D.rf (pv g z)) = o.testBit (D.rf z) := by
    rw [Bool.eq_iff_iff, hx'.odd _ (hg.rf_lt _ hz'), hx.odd _ (hg.rf_lt _ hz), rf_pv hM hg g hz,
      mem_smul_odd_iff]
  unfold col
  rw [hm, ho, porb_pv hx g hx' D.K hz]
  congr 2
  have hl := porb_lt hx D.K hz
  generalize D.porb c D.K z = l at hl ⊢
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons, List.foldr_cons, List.foldr_cons,
      val_pv hM hg g (hl y (by simp)) hz, ih fun y' hy' => hl y' (by simp [hy'])]

omit hM hg in
theorem cols2With_eq (h : ℕ → ℕ) (m o c : ℕ) : D.cols2With h m o c =
    (List.range D.orb.d).map fun z => (D.col m o c z, D.refine h (D.cols m o c) z) := by
  simp only [cols2With, cols]
  rw [zipIdx_map_range, List.map_map]
  rfl

omit hM hg in
theorem refine_eq (h : ℕ → ℕ) (m o c z : ℕ) : D.refine h (D.cols m o c) z =
    ((List.range D.orb.d).map fun y => h (D.col m o c y * D.nv + D.val z y)).sum := by
  rw [refine, cols, zipIdx_map_range, List.map_map]
  rfl

/-- Refined colours are invariant. -/
theorem refine_pv (h : ℕ → ℕ) {x : Invt G} {m o c m' o' c' : ℕ} (hx : RepSpec D ρ φ x m o c)
    (g : G) (hx' : RepSpec D ρ φ (g • x) m' o' c') {z : ℕ} (hz : z < D.orb.d) :
    D.refine h (D.cols m' o' c') (pv g z) = D.refine h (D.cols m o c) z := by
  rw [refine_eq, refine_eq, ← sum_range_perm D.orb.d (pv g)
    (fun y hy => OrbitCertificate.Data.pv_lt hy) (fun y hy y' hy' e => pv_injOn g hy hy' e)
    (fun y => h (D.col m' o' c' y * D.nv + D.val (pv g z) y))]
  refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
  have hy := List.mem_range.1 hy
  simp only [Function.comp_apply]
  rw [col_pv hM hg hx g hx' hy, val_pv hM hg g hy hz]

/-- **Fingerprints are invariant** under conjugation. -/
theorem fingerprintWith_smul (h : ℕ → ℕ) {x : Invt G} {m o c m' o' c' : ℕ}
    (hx : RepSpec D ρ φ x m o c) (g : G) (hx' : RepSpec D ρ φ (g • x) m' o' c') :
    fingerprintWith h (D.cols2With h m' o' c') = fingerprintWith h (D.cols2With h m o c) := by
  rw [fingerprintWith, fingerprintWith, cols2With_eq, cols2With_eq, List.map_map, List.map_map,
    ← sum_range_perm D.orb.d (pv g)
    (fun y hy => OrbitCertificate.Data.pv_lt hy) (fun y hy y' hy' e => pv_injOn g hy hy' e)
    ((fun e : ℕ × ℕ => h (h e.1 + e.2)) ∘
      fun z => (D.col m' o' c' z, D.refine h (D.cols m' o' c') z))]
  refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
  have hy := List.mem_range.1 hy
  simp only [Function.comp_apply]
  rw [col_pv hM hg hx g hx' hy, refine_pv hM hg h hx g hx' hy]

theorem fingerprint_smul {x : Invt G} {m o c m' o' c' : ℕ} (hx : RepSpec D ρ φ x m o c) (g : G)
    (hx' : RepSpec D ρ φ (g • x) m' o' c') :
    fingerprint (D.cols2 m' o' c') = fingerprint (D.cols2 m o c) :=
  fingerprintWith_smul hM hg mix hx g hx'

end Data

end Hurwitz.ChainCertificate
