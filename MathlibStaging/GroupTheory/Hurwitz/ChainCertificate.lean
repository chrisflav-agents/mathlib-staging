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

/-! ### Braid words on codes of lists -/

/-- The code of a list of entries `< 64`: its digits in base `64`, least significant first. -/
def lcode : List ℕ → ℕ
  | [] => 0
  | a :: l => a + 64 * lcode l

/-- The Hurwitz move `m` (as `Hurwitz.Certificate.Tables.move`) on the code `s` of a list of
length `len`, by arithmetic on the digits. -/
def nmove (cj : ℕ → ℕ → ℕ) (len m s : ℕ) : ℕ :=
  if m / 2 + 1 < len then
    let p := 64 ^ (m / 2)
    let a := s / p % 64
    let b := s / (64 * p) % 64
    let s₀ := s - a * p - b * (64 * p)
    if m % 2 = 0 then s₀ + cj a b * p + a * (64 * p) else s₀ + b * p + cj b a * (64 * p)
  else s

/-- The braid word encoded by `c` (base `32`, digits `move + 1`, as
`Hurwitz.Certificate.Tables.runBase 32`) on the code `s` of a list of length `len`. The test
`s' = 0` makes the kernel evaluate every intermediate code, so that no long chain of pending
moves is built. -/
def nrun (cj : ℕ → ℕ → ℕ) (len : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, s => s
  | f + 1, c, s =>
    if c = 0 then s else
      let s' := nmove cj len (c % 32 - 1) s
      if s' = 0 then nrun cj len f (c / 32) 0 else nrun cj len f (c / 32) s'

/-- A braid word given as a list of chunks, each a braid word encoded in base `32` (see
`nrun`), on the code `s` of a list of length `len`. Splitting long braid words into chunks keeps
the numbers decoded by the kernel small. -/
def nrunL (cj : ℕ → ℕ → ℕ) (len f : ℕ) (cs : List ℕ) (s : ℕ) : ℕ :=
  cs.foldl (fun s c => nrun cj len f c s) s

/-- A braid word given as a list of chunks, on lists (`Hurwitz.Certificate.Tables.runBase 32` for
each chunk). -/
def runL (D : Tables) (f : ℕ) (cs : List ℕ) (l : List ℕ) : List ℕ :=
  cs.foldl (fun l c => D.runBase 32 f c l) l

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
  /-- For every representative `w` and `t < n`: (index of the target representative `w'`, the
  word `u` in `T` (base `64`), the list of pair elements, the braid word taking `w ++ [t]` to
  `conj (g_u) w' ++ pairs ps`, as a list of chunks (see `nrunL`)). The table of `orb` is not
  used. -/
  table : List (List (ℕ × ℕ × List ℕ × List ℕ))

namespace Data

variable (D : Data)

/-- The chain certificate of the representative with index `i`. -/
def chain (i : ℕ) : Chain := D.chains.getD i default

/-- The points `y, p y, …, p^(k-1) y` for the permutation `p` with code `c`. -/
def porb (c : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, y => y :: porb c k (D.orb.pval c y)

/-- The increment of `mix`. -/
def mixA : ℕ := 0x9E3779B97F4A7C15

/-- The first multiplier of `mix`. -/
def mixB : ℕ := 0xBF58476D1CE4E5B9

/-- The second multiplier of `mix`. -/
def mixC : ℕ := 0x94D049BB133111EB

/-- A hash of natural numbers (the finalizer of SplitMix64, of the argument plus `mixA`). -/
def mix (a : ℕ) : ℕ :=
  let z := (a + mixA) % 2 ^ 64
  let z := (z ^^^ (z >>> 30)) * mixB % 2 ^ 64
  let z := (z ^^^ (z >>> 27)) * mixC % 2 ^ 64
  z ^^^ (z >>> 31)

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
    (OrbitCertificate.Data.decode 64 32 e.1).all (decide <| · < r.gens.length) &&
      u.all (decide <| · < D.orb.n) &&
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

/-- The check of one table entry for the representative `w` and `t` (as
`Hurwitz.OrbitCertificate.Data.checkEntry`), with the braid word run on the code of the list, in
chunks (`nrunL`). -/
def checkEntryC (w : List ℕ) (t : ℕ) (e : ℕ × ℕ × List ℕ × List ℕ) : Bool :=
  let r := D.orb.rep e.1
  let u := OrbitCertificate.Data.word e.2.1
  let tgt := r.w.map (D.orb.conjU u) ++ pairs e.2.2.1
  decide (e.1 < D.orb.reps.length) && u.all (decide <| · < D.orb.n) &&
    (w ++ [t]).all (decide <| · < 64) && tgt.all (decide <| · < 64) &&
    tgt.length == w.length + 1 &&
    nrunL D.orb.cj (w.length + 1) D.orb.mfuel e.2.2.2 (lcode (w ++ [t])) == lcode tgt &&
    e.2.2.1.all fun p => decide (p < D.orb.n) &&
      (D.orb.sub r.sub).mask.testBit (D.orb.conjU u.reverse p)

/-- The check of the entry `t` of the row `i` of the table. -/
def checkEntryAt (i t : ℕ) : Bool :=
  D.checkEntryC (D.orb.rep i).w t ((D.table.getD i []).getD t default)

/-- The checks of the entries `t ∈ [lo, lo + len)` of the row `i` of the table. -/
def checkEntriesC (i lo len : ℕ) : Bool := (List.range' lo len).all (D.checkEntryAt i)

/-- The check of the row `i` of the table. -/
def checkRowC (i : ℕ) : Bool :=
  (D.table.getD i []).length == D.orb.n && D.checkEntriesC i 0 D.orb.n

/-- The checks of the rows with indices in `[lo, lo + len)`. -/
def checkRowsC (lo len : ℕ) : Bool := (List.range' lo len).all D.checkRowC

/-- The check that `val` is invariant under the simple generator `s`. -/
def checkValGen (s : ℕ) : Bool :=
  (List.range D.orb.d).all fun y => (List.range D.orb.d).all fun z =>
    D.val (D.orb.rp s z) (D.orb.rp s y) == D.val z y

/-- The check that the masks `rm v y` describe `val` for the point `y`, with values `< nv`. -/
def checkRmRow (y : ℕ) : Bool :=
  (List.range D.nv).all (fun v => (List.range D.orb.d).all fun z =>
    (D.rm v y).testBit z == (D.val z y == v)) &&
    (List.range D.orb.d).all fun z => decide (D.val z y < D.nv)

/-- The checks of `rm` for the points in `[lo, lo + len)`. -/
def checkRmRows (lo len : ℕ) : Bool := (List.range' lo len).all D.checkRmRow

/-- The remaining global checks: the points `rf` are equivariant under the simple generators,
the simple roots are points of the simple generators, the words `rwords` take the first of
them to every point, the fingerprints of the representatives are strictly increasing and `[]`
is a representative. -/
def checkRest : Bool :=
  let d := D.orb.d
  (List.range d).all (fun z => decide (D.rf z < D.orb.n) &&
      D.orb.simple.all fun s => D.rf (D.orb.rp s z) == D.orb.cj s (D.rf z)) &&
    D.sroots.length == D.orb.simple.length && !D.sroots.isEmpty &&
    (D.orb.simple.zip D.sroots).all (fun e => decide (e.2 < d) && D.rf e.2 == e.1) &&
    D.rwords.length == d &&
    (D.rwords.zipIdx.all fun e =>
      (OrbitCertificate.Data.word e.1).all (decide <| · < D.orb.n) &&
        D.orb.applyU (OrbitCertificate.Data.word e.1) (D.sroots.headD 0) == e.2) &&
    decide (0 < d) && decide (D.chains.length = D.orb.reps.length) &&
    OrbitCertificate.Data.increasing (D.chains.map (·.fp)) && D.orb.reps.any (·.w == [])

/-- The global checks (`checkValGen` for the simple generators, `checkRmRow` for all points and
`checkRest`). -/
def checkGlobal : Bool :=
  D.orb.simple.all D.checkValGen && D.checkRmRows 0 D.orb.d && D.checkRest

end Data

/-! ### Codes of lists -/

theorem lcode_append (u v : List ℕ) : lcode (u ++ v) = lcode u + 64 ^ u.length * lcode v := by
  induction u with
  | nil => simp [lcode]
  | cons a u ih =>
    simp only [List.cons_append, lcode, ih, List.length_cons, pow_succ]
    ring

theorem lcode_lt {u : List ℕ} (h : ∀ x ∈ u, x < 64) : lcode u < 64 ^ u.length := by
  induction u with
  | nil => simp [lcode]
  | cons a u ih =>
    have ha := h a (by simp)
    have ih := ih fun x hx => h x (by simp [hx])
    simp only [lcode, List.length_cons, pow_succ]
    omega

theorem lcode_inj : ∀ {u v : List ℕ}, (∀ x ∈ u, x < 64) → (∀ x ∈ v, x < 64) →
    u.length = v.length → lcode u = lcode v → u = v
  | [], [], _, _, _, _ => rfl
  | a :: u, b :: v, hu, hv, hl, h => by
    have ha := hu a (by simp)
    have hb := hv b (by simp)
    simp only [lcode] at h
    have e1 : a = b := by omega
    have e2 : lcode u = lcode v := by omega
    rw [e1, lcode_inj (fun x hx => hu x (by simp [hx])) (fun x hx => hv x (by simp [hx]))
      (by simpa using hl) e2]
  | [], _ :: _, _, _, hl, _ => absurd hl (by simp)
  | _ :: _, [], _, _, hl, _ => absurd hl (by simp)

section move

variable (D : Tables) (hcj : ∀ a b, D.cj a b < 64)
include hcj

omit hcj in
theorem move_length (m : ℕ) (l : List ℕ) : (D.move m l).length = l.length := by
  unfold Tables.move
  split
  · rename_i a b r h
    have := congrArg List.length h
    simp only [List.length_drop, List.length_cons] at this
    split_ifs <;> simp <;> omega
  · rfl

theorem move_lt64 (m : ℕ) {l : List ℕ} (hl : ∀ x ∈ l, x < 64) : ∀ x ∈ D.move m l, x < 64 := by
  unfold Tables.move
  split
  · rename_i a b r h
    have hd : ∀ x ∈ l.drop (m / 2), x < 64 := fun x hx => hl x (List.mem_of_mem_drop hx)
    rw [h] at hd
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hl x (List.mem_of_mem_take hx)
    · split_ifs at hx with hm
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact hcj _ _
        · exact hd _ (by simp)
        · exact hd _ (by simp [hx])
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact hd _ (by simp)
        · exact hcj _ _
        · exact hd _ (by simp [hx])
  · exact hl

omit hcj in
theorem nmove_spec (m : ℕ) {l : List ℕ} (hl : ∀ x ∈ l, x < 64) :
    nmove D.cj l.length m (lcode l) = lcode (D.move m l) := by
  have hlen : (l.drop (m / 2)).length = l.length - m / 2 := List.length_drop ..
  rcases hd : l.drop (m / 2) with _ | ⟨a, _ | ⟨b, r⟩⟩
  · have hc : ¬ m / 2 + 1 < l.length := by rw [hd] at hlen; simp at hlen; omega
    simp only [nmove, hc, ↓reduceIte, Tables.move, hd]
  · have hc : ¬ m / 2 + 1 < l.length := by rw [hd] at hlen; simp at hlen; omega
    simp only [nmove, hc, ↓reduceIte, Tables.move, hd]
  · rw [hd] at hlen
    simp only [List.length_cons] at hlen
    have hc : m / 2 + 1 < l.length := by omega
    have hdl : ∀ x ∈ l.drop (m / 2), x < 64 := fun x hx => hl x (List.mem_of_mem_drop hx)
    rw [hd] at hdl
    have ha : a < 64 := hdl a (by simp)
    have hb : b < 64 := hdl b (by simp)
    have htl : (l.take (m / 2)).length = m / 2 := by simp; omega
    have hA := lcode_lt (u := l.take (m / 2)) fun x hx => hl x (List.mem_of_mem_take hx)
    rw [htl] at hA
    have hl' : l = l.take (m / 2) ++ a :: b :: r := by rw [← hd, List.take_append_drop]
    simp only [Tables.move, hd]
    unfold nmove
    simp only [hc, ↓reduceIte]
    set A := lcode (l.take (m / 2))
    set P := 64 ^ (m / 2)
    set R := lcode r
    have hP : 0 < P := pow_pos (by norm_num) _
    have hs : lcode l = A + P * (a + 64 * (b + 64 * R)) := by
      conv_lhs => rw [hl']
      rw [lcode_append, htl]
      simp [lcode, P, A, R]
    have h1 : lcode l / P = a + 64 * (b + 64 * R) := by
      rw [hs, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hA, zero_add]
    have h2 : lcode l / P % 64 = a := by
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    have h3 : lcode l / (64 * P) % 64 = b := by
      rw [mul_comm, ← Nat.div_div_eq_div_mul, h1, Nat.add_mul_div_left _ _ (by norm_num),
        Nat.div_eq_of_lt ha, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    have h4 : lcode l - a * P - b * (64 * P) = A + P * (64 * (64 * R)) := by
      have : A + P * (a + 64 * (b + 64 * R)) =
          A + P * (64 * (64 * R)) + b * (64 * P) + a * P := by ring
      rw [hs, this, Nat.add_sub_cancel, Nat.add_sub_cancel]
    simp only [h2, h3, h4]
    rw [lcode_append, htl]
    split_ifs
    · simp only [lcode, P, A, R]
      ring
    · simp only [lcode, P, A, R]
      ring

theorem nrun_spec : ∀ (f c : ℕ) {l : List ℕ}, (∀ x ∈ l, x < 64) →
    nrun D.cj l.length f c (lcode l) = lcode (D.runBase 32 f c l)
  | 0, _, _, _ => rfl
  | f + 1, c, l, hl => by
    have hm := nmove_spec D (c % 32 - 1) hl
    have ih := nrun_spec f (c / 32) (move_lt64 D hcj (c % 32 - 1) hl)
    rw [move_length] at ih
    simp only [nrun, Tables.runBase]
    split_ifs with hc h0
    · rfl
    · have : lcode (D.move (c % 32 - 1) l) = 0 := hm ▸ h0
      rw [this] at ih
      exact ih
    · rw [hm]
      exact ih

omit hcj in
theorem Tables.runBase_length : ∀ (f c : ℕ) (l : List ℕ), (D.runBase 32 f c l).length = l.length
  | 0, _, _ => rfl
  | f + 1, c, l => by
    simp only [Tables.runBase]
    split_ifs
    · rfl
    · rw [Tables.runBase_length f, move_length]

theorem Tables.runBase_lt' : ∀ (f c : ℕ) (l : List ℕ), (∀ x ∈ l, x < 64) →
    ∀ x ∈ D.runBase 32 f c l, x < 64
  | 0, _, _, hl => hl
  | f + 1, c, l, hl => by
    simp only [Tables.runBase]
    split_ifs
    · exact hl
    · exact Tables.runBase_lt' f _ _ (move_lt64 D hcj _ hl)

end move

theorem nrunL_spec {D : Tables} (hcj : ∀ a b, D.cj a b < 64) (f : ℕ) :
    ∀ (cs : List ℕ) {l : List ℕ}, (∀ x ∈ l, x < 64) →
      nrunL D.cj l.length f cs (lcode l) = lcode (runL D f cs l)
  | [], _, _ => rfl
  | c :: cs, l, hl => by
    have ih := nrunL_spec hcj f cs (Tables.runBase_lt' D hcj f c l hl)
    rw [Tables.runBase_length, ← nrun_spec D hcj f c hl] at ih
    exact ih

theorem runL_length (D : Tables) (f : ℕ) :
    ∀ (cs : List ℕ) (l : List ℕ), (runL D f cs l).length = l.length
  | [], _ => rfl
  | c :: cs, l => (runL_length D f cs (D.runBase 32 f c l)).trans (Tables.runBase_length D f c l)

theorem runL_lt64 {D : Tables} (hcj : ∀ a b, D.cj a b < 64) (f : ℕ) :
    ∀ (cs : List ℕ) {l : List ℕ}, (∀ x ∈ l, x < 64) → ∀ x ∈ runL D f cs l, x < 64
  | [], _, hl => hl
  | c :: cs, l, hl => runL_lt64 hcj f cs (Tables.runBase_lt' D hcj f c l hl)

section runL

variable {G : Type*} [Group G] {D : Tables} {elem ρ : ℕ → G} (hM : D.IsModel elem ρ)
include hM

theorem runL_lt (f : ℕ) : ∀ (cs : List ℕ) {l : List ℕ}, (∀ x ∈ l, x < D.n) →
    ∀ x ∈ runL D f cs l, x < D.n
  | [], _, hl => hl
  | c :: cs, _, hl => runL_lt f cs (Tables.runBase_lt hM 32 f c hl)

theorem runL_equiv (f : ℕ) : ∀ (cs : List ℕ) {l : List ℕ}, (∀ x ∈ l, x < D.n) →
    l.map ρ ∼ₕ (runL D f cs l).map ρ
  | [], _, _ => HurwitzEquiv.refl _
  | c :: cs, _, hl => (Tables.runBase_equiv hM 32 f c hl).trans
      (runL_equiv f cs (Tables.runBase_lt hM 32 f c hl))

end runL

/-! ### Combining checks -/

namespace Data

variable {D : Data}

theorem checkReps_add (lo a b : ℕ) :
    D.checkReps lo (a + b) = (D.checkReps lo a && D.checkReps (lo + a) b) := by
  rw [checkReps, checkReps, checkReps, ← List.range'_append_1, List.all_append]

theorem checkEntriesC_add (i lo a b : ℕ) :
    D.checkEntriesC i lo (a + b) = (D.checkEntriesC i lo a && D.checkEntriesC i (lo + a) b) := by
  rw [checkEntriesC, checkEntriesC, checkEntriesC, ← List.range'_append_1, List.all_append]

theorem checkRowC_of {i : ℕ} (hl : (D.table.getD i []).length = D.orb.n)
    (h : D.checkEntriesC i 0 D.orb.n = true) : D.checkRowC i = true := by
  rw [checkRowC, hl, h, beq_self_eq_true, Bool.and_self]

theorem checkRowsC_add (lo a b : ℕ) :
    D.checkRowsC lo (a + b) = (D.checkRowsC lo a && D.checkRowsC (lo + a) b) := by
  rw [checkRowsC, checkRowsC, checkRowsC, ← List.range'_append_1, List.all_append]

theorem checkRowsC_mul (lo s k : ℕ) (h : ∀ c < k, D.checkRowsC (lo + c * s) s = true) :
    D.checkRowsC lo (k * s) = true := by
  induction k with
  | zero => simp [checkRowsC]
  | succ k ih =>
    rw [checkRowsC, Nat.succ_mul, ← List.range'_append_1, List.all_append]
    rw [checkRowsC] at ih
    rw [ih fun c hc => h c (by omega)]
    simpa [checkRowsC] using h k (by omega)

theorem checkEntryC_spec (hcj : ∀ a b, D.orb.cj a b < 64) {w : List ℕ} {t : ℕ}
    {e : ℕ × ℕ × List ℕ × List ℕ} (h : D.checkEntryC w t e = true) :
    e.1 < D.orb.reps.length ∧ (∀ x ∈ OrbitCertificate.Data.word e.2.1, x < D.orb.n) ∧
      runL D.orb.tables D.orb.mfuel e.2.2.2 (w ++ [t]) =
        (D.orb.rep e.1).w.map (D.orb.conjU (OrbitCertificate.Data.word e.2.1)) ++
          pairs e.2.2.1 ∧
      ∀ p ∈ e.2.2.1, p < D.orb.n ∧ (D.orb.sub (D.orb.rep e.1).sub).mask.testBit
        (D.orb.conjU (OrbitCertificate.Data.word e.2.1).reverse p) = true := by
  simp only [checkEntryC, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, ?_, h7⟩
  have hl : (w ++ [t]).length = w.length + 1 := by simp
  have := nrunL_spec (D := D.orb.tables) hcj D.orb.mfuel e.2.2.2 h3
  rw [OrbitCertificate.Data.tables_cj, hl, h6] at this
  refine lcode_inj (runL_lt64 hcj _ _ h3) h4 ?_ this.symm
  rw [h5, runL_length, hl]

theorem checkReps_mul (lo s k : ℕ) (h : ∀ c < k, D.checkReps (lo + c * s) s = true) :
    D.checkReps lo (k * s) = true := by
  induction k with
  | zero => simp [checkReps]
  | succ k ih =>
    rw [checkReps, Nat.succ_mul, ← List.range'_append_1, List.all_append]
    rw [checkReps] at ih
    rw [ih fun c hc => h c (by omega)]
    simpa [checkReps] using h k (by omega)

end Data

/-! ### Soundness of the checker -/

open Hurwitz.OrbitCertificate.Data (W prodW)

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
  simp only [checkGlobal, checkValGen, checkRmRows, checkRmRow, checkRest, Bool.and_eq_true,
    List.all_eq_true, List.mem_range, List.mem_range'_1, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, List.any_eq_true] at h
  obtain ⟨⟨h1, h2⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩⟩ := h
  refine ⟨h1, fun y hy v hv z hz => ?_, fun y hy z hz => (h2 y ⟨Nat.zero_le _, by omega⟩).2 z hz,
    fun z hz => (h4 z hz).1, fun z hz s hs => (h4 z hz).2 s hs, h5, h6, h7, h8, h9, h10, h11,
    h12, h13⟩
  have := (h2 y ⟨Nat.zero_le _, by omega⟩).1 v hv z hz
  rw [Bool.eq_iff_iff] at this ⊢
  simpa using this

theorem checkGlobal_of (h1 : ∀ s ∈ D.orb.simple, D.checkValGen s = true)
    (h2 : D.checkRmRows 0 D.orb.d = true) (h3 : D.checkRest = true) : D.checkGlobal = true := by
  simp only [checkGlobal, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨h1, h2⟩, h3⟩

theorem checkSubs_of_forall {D : OrbitCertificate.Data}
    (h : ∀ j < D.subs.length, D.checkSub (D.sub j) = true) : D.checkSubs = true := by
  simp only [OrbitCertificate.Data.checkSubs, List.all_eq_true]
  intro s hs
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hs
  have := h j hj
  rwa [OrbitCertificate.Data.sub, getD_eq hj] at this

/-- The checks of `rm` combine. -/
theorem checkRmRows_add (lo a b : ℕ) :
    D.checkRmRows lo (a + b) = (D.checkRmRows lo a && D.checkRmRows (lo + a) b) := by
  rw [checkRmRows, checkRmRows, checkRmRows, ← List.range'_append_1, List.all_append]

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

/-! #### Candidates -/

omit hM hg in
theorem testBit_colMask {F : ℕ → ℕ × ℕ} {b : ℕ} (hb : b < D.orb.d) (y : ℕ) :
    (colMask ((List.range D.orb.d).map F) b).testBit y = true ↔ y < D.orb.d ∧ F y = F b := by
  have hgb : ((List.range D.orb.d).map F).getD b (0, 0) = F b := by
    rw [getD_eq (by simpa using hb)]
    simp
  simp only [colMask, hgb, testBit_bitsOf, zipIdx_map_range, List.map_map, List.filter_map,
    List.mem_map, List.mem_filter, List.mem_range, Function.comp_apply, beq_iff_eq]
  constructor
  · rintro ⟨y', ⟨hy', e⟩, rfl⟩
    exact ⟨hy', e⟩
  · rintro ⟨hy, e⟩
    exact ⟨y, ⟨hy, e⟩, rfl⟩

omit hM hg in
theorem testBit_cmask_foldl (M : ℕ × ℕ → ℕ) (c : ℕ) :
    ∀ (π : List (ℕ × ℕ)) (init z : ℕ),
      (π.foldl (fun acc e => ((D.porb c D.K e.1).zip (D.porb c D.K e.2)).foldl
        (fun acc f => acc &&& M f) acc) init).testBit z = true ↔
      init.testBit z = true ∧ ∀ e ∈ π, ∀ f ∈ (D.porb c D.K e.1).zip (D.porb c D.K e.2),
        (M f).testBit z = true
  | [], init, z => by simp
  | e :: π, init, z => by
    rw [List.foldl_cons, testBit_cmask_foldl M c π, testBit_foldl_and]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

/-- The candidates: an element `g` of the stabilizer of `x` mapping the points `bⱼ` to `yⱼ`
maps `b` into the candidate mask. -/
theorem testBit_cmask {x : Invt G} {m o c : ℕ} (hx : RepSpec D ρ φ x m o c) {g : G}
    (hgx : g • x = x) {π : List (ℕ × ℕ)} (hπ : ∀ e ∈ π, e.1 < D.orb.d ∧ pv g e.1 = e.2) {b : ℕ}
    (hb : b < D.orb.d) : (D.cmask (D.cols2 m o c) c π b).testBit (pv g b) = true := by
  have hx' : RepSpec D ρ φ (g • x) m o c := by rw [hgx]; exact hx
  have hgb := OrbitCertificate.Data.pv_lt (φ := φ) (g := g) hb
  unfold cmask
  rw [testBit_cmask_foldl]
  refine ⟨?_, fun e he f hf => ?_⟩
  · rw [cols2, cols2With_eq, testBit_colMask hb]
    refine ⟨hgb, ?_⟩
    rw [col_pv hM hg hx g hx' hb, refine_pv hM hg mix hx g hx' hb]
  · obtain ⟨he1, he2⟩ := hπ e he
    rw [← he2, porb_pv hx g hx' D.K he1] at hf
    obtain ⟨hf1, hf2⟩ := zip_map_self _ hf
    have hf1' := porb_lt hx D.K he1 _ hf1
    rw [hf2, hg.rm_iff _ (OrbitCertificate.Data.pv_lt hf1') _ (hg.val_lt _ hf1' _ hb) _ hgb,
      val_pv hM hg g hf1' hb, beq_self_eq_true]

omit hM hg in
theorem mem_candList {m z : ℕ} (hz : z < D.orb.d) (h : m.testBit z = true) : z ∈ D.candList m :=
  List.mem_filter.2 ⟨List.mem_range.2 hz, h⟩

/-- **Dead subtrees**: no element of the stabilizer of `x` maps the points `bⱼ` to `yⱼ`. -/
theorem dead_spec {x : Invt G} {m o c : ℕ} (hx : RepSpec D ρ φ x m o c) {g : G}
    (hgx : g • x = x) : ∀ (f : ℕ) (π : List (ℕ × ℕ)) (ord hs rest : List ℕ),
      D.dead (D.cols2 m o c) c f π ord hs = some rest →
      (∀ e ∈ π, e.1 < D.orb.d ∧ pv g e.1 = e.2) → (∀ b ∈ ord, b < D.orb.d) → False
  | 0, _, _, _, _, h, _, _ => by simp [dead] at h
  | _ + 1, _, _, [], _, h, _, _ => by simp [dead] at h
  | f + 1, π, ord, h :: hs, rest, hd, hπ, hord => by
    unfold dead at hd
    split_ifs at hd with h0 h1
    · rcases ord with _ | ⟨b, ord'⟩
      · simp at hd
      · simp only at hd
        have hb := hord b (by simp)
        obtain ⟨h₁, h₂, e⟩ := foldl_bind_eq_some _ _ hs rest hd (pv g b)
          (mem_candList (OrbitCertificate.Data.pv_lt hb) (testBit_cmask hM hg hx hgx hπ hb))
        refine dead_spec hx hgx f _ ord' h₁ h₂ e (fun e' he' => ?_)
          fun b' hb' => hord b' (by simp [hb'])
        rcases List.mem_append.1 he' with he' | he'
        · exact hπ e' he'
        · rw [List.mem_singleton] at he'
          subst he'
          exact ⟨hb, rfl⟩
    · have := testBit_cmask hM hg hx hgx hπ h1.1
      rw [h1.2, Nat.zero_testBit] at this
      exact Bool.false_ne_true this

/-! #### Stabilizer chains -/

omit hM hg in
theorem pv_inv {h : G} {y y' : ℕ} (hy : y < D.orb.d) (e : pv h y = y') : pv h⁻¹ y' = y := by
  rw [← e, ← OrbitCertificate.Data.pv_mul _ _ hy, inv_mul_cancel, OrbitCertificate.Data.pv_one]

omit hM hg in
/-- The products of words in the stabilizer generators lie in `equivStab`. -/
theorem expandW_mem {r : Rep}
    (hgen : ∀ g ∈ r.gens, (∀ y ∈ g.1, y < D.orb.n) ∧ prodW ρ g.1 ∈ equivStab (W ρ r)) {c : ℕ}
    (hc : ∀ i ∈ OrbitCertificate.Data.decode 64 32 c, i < r.gens.length) :
    (∀ y ∈ expandW r c, y < D.orb.n) ∧ prodW ρ (expandW r c) ∈ equivStab (W ρ r) := by
  rw [expandW]
  generalize OrbitCertificate.Data.decode 64 32 c = l at hc ⊢
  induction l with
  | nil => exact ⟨by simp, by simp [prodW]⟩
  | cons i l ih =>
    have hil : i < r.gens.length := hc i (by simp)
    obtain ⟨ih1, ih2⟩ := ih fun j hj => hc j (by simp [hj])
    have hmem : r.gens.getD i ([], 0) ∈ r.gens := by
      rw [getD_eq hil]
      exact List.getElem_mem hil
    obtain ⟨hg1, hg2⟩ := hgen _ hmem
    simp only [List.flatMap_cons, List.mem_append, prodW, List.map_append, List.prod_append]
    exact ⟨fun y hy => hy.elim (hg1 y) (ih1 y), (equivStab _).mul_mem hg2 ih2⟩

/-- An element of the stabilizer fixing the base points is `1`, if the simple roots have no
other candidates. -/
theorem eq_one_of_fix (hinj : Function.Injective φ) {x : Invt G} {m o c : ℕ}
    (hx : RepSpec D ρ φ x m o c) {π : List (ℕ × ℕ)}
    (hs : ∀ s ∈ D.sroots, D.cmask (D.cols2 m o c) c π s = 2 ^ s) {a : G} (ha : a • x = x)
    (hπ : ∀ e ∈ π, e.1 < D.orb.d ∧ pv a e.1 = e.2) : a = 1 := by
  have hzip2 : (D.orb.simple.zip D.sroots).map Prod.snd = D.sroots :=
    List.map_snd_zip (by rw [hg.sroots_len])
  have hzip1 : (D.orb.simple.zip D.sroots).map Prod.fst = D.orb.simple :=
    List.map_fst_zip (by rw [hg.sroots_len])
  have hsd : ∀ s ∈ D.sroots, s < D.orb.d := by
    intro s hs'
    rw [← hzip2] at hs'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs'
    exact (hg.sroots e he).1
  have hfix : ∀ s ∈ D.sroots, pv a s = s := by
    intro s hs'
    have := testBit_cmask hM hg hx ha hπ (hsd s hs')
    rw [hs s hs', Nat.testBit_two_pow, decide_eq_true_eq] at this
    exact this.symm
  have hcomm : ∀ k ∈ D.orb.simple, a * ρ k = ρ k * a := by
    intro k hk
    rw [← hzip1] at hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
    obtain ⟨he1, he2⟩ := hg.sroots e he
    have := rf_pv hM hg a he1
    rw [hfix e.2 (hzip2 ▸ List.mem_map_of_mem he), he2] at this
    calc a * ρ e.1 = a * ρ e.1 * a⁻¹ * a := by group
      _ = ρ e.1 * a := by rw [← this]
  have hcen : ∀ g : G, a * g = g * a := by
    refine induction_simple hM (P := fun g => a * g = g * a) (by group) fun s hs' g ih => ?_
    rw [← mul_assoc, hcomm s hs', mul_assoc, ih, mul_assoc]
  set r₀ := D.sroots.headD 0
  have hr₀ : r₀ ∈ D.sroots := by
    rcases h : D.sroots with _ | ⟨s, l⟩
    · exact absurd h hg.sroots_ne
    · simp [r₀, h]
  have hall : ∀ y < D.orb.d, pv a y = y := by
    intro y hy
    have hy' : y < D.rwords.length := by rw [hg.rwords_len]; exact hy
    have hmem : (D.rwords[y], y) ∈ D.rwords.zipIdx := by
      have := List.getElem_mem (l := D.rwords.zipIdx) (n := y) (by simpa using hy')
      simpa using this
    obtain ⟨hu, happ⟩ := hg.rwords _ hmem
    rw [OrbitCertificate.Data.applyU_eq hM hu (hsd r₀ hr₀)] at happ
    simp only at happ
    rw [← happ, ← OrbitCertificate.Data.pv_mul _ _ (hsd r₀ hr₀), hcen,
      OrbitCertificate.Data.pv_mul _ _ (hsd r₀ hr₀), hfix r₀ hr₀]
  refine hinj ?_
  ext i
  have := hall i i.isLt
  simp only [OrbitCertificate.Data.pv, i.isLt, dite_true] at this
  simp [this]

omit hM hg in
theorem fixed_pairs {a : G} {l : List ℕ} (hl : ∀ b ∈ l, b < D.orb.d) (h : ∀ b ∈ l, pv a b = b) :
    ∀ e ∈ l.map (fun b' => (b', b')), e.1 < D.orb.d ∧ pv a e.1 = e.2 := by
  intro e he
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
  exact ⟨hl b hb, h b hb⟩

/-- **Stabilizer chains.** If the chain of a representative `r` is correct, every element of
the stabilizer of the invariants of `r` is in `equivStab`. -/
theorem stabilizer_sub_of_chain (hinj : Function.Injective φ) {r : Rep} {m o : ℕ}
    (hx : RepSpec D ρ φ (inv (W ρ r)) m o r.pcode)
    (hgen : ∀ g ∈ r.gens, (∀ y ∈ g.1, y < D.orb.n) ∧ prodW ρ g.1 ∈ equivStab (W ρ r))
    {ch : Chain} (hch : D.checkChain r (D.cols2 m o r.pcode) ch = true) (a : G)
    (ha : a • inv (W ρ r) = inv (W ρ r)) : a ∈ equivStab (W ρ r) := by
  simp only [checkChain, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hch
  obtain ⟨⟨⟨hord, hlen⟩, hlev⟩, hsr⟩ := hch
  set x := inv (W ρ r)
  set cs2 := D.cols2 m o r.pcode
  set M := ch.levels.length
  have hordd : ∀ {l : List ℕ}, l ⊆ ch.ord → ∀ b ∈ l, b < D.orb.d := fun hl b hb => hord b (hl hb)
  have key : ∀ j ≤ M, ∀ a : G, a • x = x → (∀ b ∈ ch.ord.take (M - j), pv a b = b) →
      a ∈ equivStab (W ρ r) := by
    intro j
    induction j with
    | zero =>
      intro _ a ha hfix
      rw [Nat.sub_zero] at hfix
      rw [eq_one_of_fix hM hg hinj hx hsr ha
        (fixed_pairs (hordd (List.take_subset _ _)) hfix)]
      exact (equivStab _).one_mem
    | succ j ih =>
      intro hj a ha hfix
      set i := M - (j + 1)
      have hi : i < M := by omega
      have hi1 : i + 1 = M - j := by omega
      have hio : i < ch.ord.length := lt_of_lt_of_le hi hlen
      have hlevi := hlev (ch.levels[i], i) (by
        have := List.getElem_mem (l := ch.levels.zipIdx) (n := i) (by simpa using hi)
        simpa using this)
      simp only [checkLevel, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hlevi
      obtain ⟨hcl, hcands⟩ := hlevi
      set b := ch.ord.getD i 0
      have hb : b = ch.ord[i] := getD_eq hio 0
      have hbd : b < D.orb.d := hord b (hb ▸ List.getElem_mem hio)
      set fixed := ch.ord.take i
      have hfx := fixed_pairs (hordd (List.take_subset _ _)) hfix
      set cl := D.candList (D.cmask cs2 r.pcode (fixed.map fun b' => (b', b')) b)
      have hz : pv a b ∈ cl :=
        mem_candList (OrbitCertificate.Data.pv_lt hbd) (testBit_cmask hM hg hx ha hfx hbd)
      obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.1 hz
      have hk' : k < ch.levels[i].length := hcl ▸ hk
      have hmem : (cl[k], ch.levels[i][k]) ∈ cl.zip ch.levels[i] := by
        have := List.getElem_mem (l := cl.zip ch.levels[i]) (n := k) (by simp [hk, hk'])
        simpa using this
      have hc := hcands _ hmem
      simp only [hkz] at hc
      unfold checkCand at hc
      split_ifs at hc with he
      · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨⟨⟨hdec, hu⟩, hfu⟩, hbz⟩ := hc
        obtain ⟨hu', hE⟩ := expandW_mem hgen hdec
        set h := prodW ρ (expandW r (ch.levels[i][k]).1)
        have hfu' : ∀ b' ∈ fixed, pv h b' = b' := fun b' hb' => by
          rw [← OrbitCertificate.Data.applyU_eq hM hu' (hordd (List.take_subset _ _) b' hb')]
          exact hfu b' hb'
        have hbz' : pv h b = pv a b := by
          rw [← OrbitCertificate.Data.applyU_eq hM hu' hbd]
          exact hbz
        have hstab : h⁻¹ • x = x := by
          have := equivStab_le _ ((equivStab _).inv_mem hE)
          rwa [MulAction.mem_stabilizer_iff] at this
        have ha' : (h⁻¹ * a) • x = x := by rw [mul_smul, ha, hstab]
        have hfix' : ∀ b' ∈ ch.ord.take (M - j), pv (h⁻¹ * a) b' = b' := by
          intro b' hb'
          have hb'd : b' < D.orb.d := hord b' (List.mem_of_mem_take hb')
          rw [← hi1, List.take_add_one, List.getElem?_eq_getElem hio, Option.toList_some,
            List.mem_append, List.mem_singleton] at hb'
          rw [OrbitCertificate.Data.pv_mul _ _ hb'd]
          rcases hb' with hb' | rfl
          · rw [hfix b' hb']
            exact pv_inv hb'd (hfu' b' hb')
          · rw [← hb]
            exact pv_inv hbd hbz'
        have := ih (by omega) _ ha' hfix'
        have e : a = h * (h⁻¹ * a) := by group
        rw [e]
        exact (equivStab _).mul_mem hE this
      · exfalso
        rw [beq_iff_eq] at hc
        refine dead_spec hM hg hx ha _ _ _ _ _ hc (fun e' he' => ?_) fun b' hb' =>
          hord b' (List.mem_of_mem_drop hb')
        rcases List.mem_append.1 he' with he' | he'
        · exact hfx e' he'
        · rw [List.mem_singleton] at he'
          subst he'
          exact ⟨hbd, rfl⟩
  exact key M le_rfl a ha (by simp)

/-! #### The representatives -/

/-- The facts extracted from `checkRep`: the representative is a normal form, the elements `a`
with `a • inv w = inv w` give Hurwitz equivalent conjugates, and the fingerprint is that of the
invariants. -/
theorem checkRep_spec (hinj : Function.Injective φ) (hs : D.orb.checkSubs = true) {i : ℕ}
    (h : D.checkRep i = true) :
    D.orb.NFOK (D.orb.rep i) ∧
      (∀ a ∈ MulAction.stabilizer G (inv (W ρ (D.orb.rep i))),
        conj a (W ρ (D.orb.rep i)) ∼ₕ W ρ (D.orb.rep i)) ∧
      RepSpec D ρ φ (inv (W ρ (D.orb.rep i))) (D.orb.sub (D.orb.rep i).sub).mask
        (bitsOf (D.orb.rep i).odd) (D.orb.rep i).pcode ∧
      (D.chain i).fp = fingerprint (D.cols2 (D.orb.sub (D.orb.rep i).sub).mask
        (bitsOf (D.orb.rep i).odd) (D.orb.rep i).pcode) := by
  simp only [checkRep, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Tables.subset_iff, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hlt, hsub'⟩, horb⟩, hodd⟩, hpc⟩, hgens⟩, hfp⟩, hcase⟩ := h
  set r := D.orb.rep i
  have hr : D.orb.NFOK r := ⟨hlt, hsub', horb⟩
  have hwn : ∀ k ∈ r.w, k < D.orb.n := fun k hk => hr.lt_of_mem hs hk
  have hgen := OrbitCertificate.Data.gens_mem hM hs hr hgens
  have hx : RepSpec D ρ φ (inv (W ρ r)) (D.orb.sub r.sub).mask (bitsOf r.odd) r.pcode :=
    ⟨fun k hk => (OrbitCertificate.Data.mem_closure_iff hM hs hr hk).symm,
      fun k hk => by
        rw [testBit_bitsOf, ← OrbitCertificate.Data.mem_oddSet_iff hM hs hr hodd hk]
        rfl,
      fun y hy => by
        rw [hpc y hy, OrbitCertificate.Data.applyU_eq hM hwn hy]
        rfl⟩
  refine ⟨hr, fun a ha => ?_, hx, hfp⟩
  rcases hcase with hsimple | hch
  · have htop : equivStab (W ρ r) = ⊤ := by
      rw [eq_top_iff, ← hM.closure_simple, Subgroup.closure_le]
      rintro _ ⟨k, hk, rfl⟩
      obtain ⟨g, hg', hgk⟩ := List.any_eq_true.1 (hsimple k hk)
      have := (hgen g hg').2
      rw [beq_iff_eq] at hgk
      rw [hgk] at this
      simpa [prodW] using this
    exact (htop ▸ Subgroup.mem_top a : a ∈ equivStab (W ρ r))
  · exact stabilizer_sub_of_chain hM hg hinj hx hgen hch a (MulAction.mem_stabilizer_iff.1 ha)

end Data

/-- **Soundness of the checker.** If the tables of `D.orb` satisfy their specification for `ρ`
and a faithful `φ`, and all checks pass, then Lewis's conjecture holds for `Set.range ρ`. -/
theorem Data.lewisConjecture {D : Data} {G : Type*} [Group G] {ρ : ℕ → G}
    {φ : G →* Equiv.Perm (Fin D.orb.d)} (hM : D.orb.IsModel ρ φ) (hinj : Function.Injective φ)
    (hcj : ∀ a b, D.orb.cj a b < 64) (hs : D.orb.checkSubs = true) (hg : D.checkGlobal = true)
    (hr : D.checkReps 0 D.orb.reps.length = true)
    (ht : D.checkRowsC 0 D.orb.reps.length = true) :
    LewisConjecture (Set.range ρ) := by
  have hg := Data.globalOK_of_check hg
  have hsq : ∀ t ∈ Set.range ρ, t * t = 1 := by
    rintro _ ⟨k, rfl⟩
    exact hM.ρ_sq k
  have hrep : ∀ i < D.orb.reps.length, D.checkRep i = true := by
    simp only [Data.checkReps, List.all_eq_true, List.mem_range'_1] at hr
    exact fun i hi => hr i ⟨Nat.zero_le _, by simpa using hi⟩
  obtain ⟨r₀, hr₀, hr₀'⟩ := hg.nil_mem
  refine lewisConjecture_of_conj_table hsq (OrbitCertificate.Data.conj_mem_range hM)
    {v | ∃ i < D.orb.reps.length, v = W ρ (D.orb.rep i)} ?_ ?_ ?_
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr₀
    refine ⟨i, hi, ?_⟩
    rw [OrbitCertificate.Data.rep, getD_eq hi]
    simp [W, hr₀']
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨k, rfl⟩
    have hx := (Data.checkRep_spec hM hg hinj hs (hrep i hi)).1
    set k' := k % D.orb.n
    have hk' : k' < D.orb.n := Nat.mod_lt _ hM.n_pos
    have hrow := ht
    simp only [Data.checkRowsC, List.all_eq_true, List.mem_range'_1] at hrow
    have hrow := hrow i ⟨Nat.zero_le _, by simpa using hi⟩
    simp only [Data.checkRowC, Data.checkEntriesC, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true, List.mem_range'_1] at hrow
    obtain ⟨-, hrow⟩ := hrow
    obtain ⟨he1, hu, he2, he3⟩ :=
      Data.checkEntryC_spec hcj (hrow k' ⟨Nat.zero_le _, by simpa using hk'⟩)
    set e := (D.table.getD i []).getD k' default
    set u := OrbitCertificate.Data.word e.2.1
    have hy := (Data.checkRep_spec hM hg hinj hs (hrep e.1 he1)).1
    refine ⟨W ρ (D.orb.rep e.1), ⟨e.1, he1, rfl⟩, prodW ρ u, e.2.2.1.map ρ, ?_, ?_⟩
    · intro y hy'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy'
      obtain ⟨hpn, hpm⟩ := he3 p hp
      refine ⟨⟨p, rfl⟩, ?_⟩
      rw [mem_closure_conj, ← OrbitCertificate.Data.conjU_reverse hM hu hpn]
      exact OrbitCertificate.Data.mem_closure_of_testBit hM hs hy hpm
    · have hl : ∀ y ∈ (D.orb.rep i).w ++ [k'], y < D.orb.n := by
        intro y hy'
        simp only [List.mem_append, List.mem_singleton] at hy'
        rcases hy' with hy' | rfl
        · exact hx.lt_of_mem hs hy'
        · exact hk'
      have := runL_equiv (OrbitCertificate.Data.tables_isModel hM) D.orb.mfuel e.2.2.2 hl
      rw [he2] at this
      simp only [List.map_append, map_pairs] at this
      rw [OrbitCertificate.Data.conj_map_conjU hM hu (fun y hy' => hy.lt_of_mem hs hy')] at this
      simpa [hM.ρ_mod k] using this
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ a hsame
    have hi' := Data.checkRep_spec hM hg hinj hs (hrep i hi)
    have hj' := Data.checkRep_spec hM hg hinj hs (hrep j hj)
    have hinv : inv (W ρ (D.orb.rep i)) = a • inv (W ρ (D.orb.rep j)) := by
      rw [← inv_conj, ← sameInv_iff]
      exact hsame
    have hxi := hi'.2.2.1
    rw [hinv] at hxi
    have hfp : (D.chain i).fp = (D.chain j).fp := by
      rw [hi'.2.2.2, hj'.2.2.2]
      exact Data.fingerprint_smul hM hg hj'.2.2.1 a hxi
    have hij : i = j := by
      have hnd := OrbitCertificate.Data.nodup_of_increasing hg.fp_inc
      have hic : i < D.chains.length := hg.chains_len ▸ hi
      have hjc : j < D.chains.length := hg.chains_len ▸ hj
      have := (hnd.getElem_inj_iff (i := i) (j := j) (hi := by simpa using hic)
        (hj := by simpa using hjc)).1
      simp only [List.getElem_map] at this
      refine this ?_
      rwa [Data.chain, Data.chain, getD_eq hic, getD_eq hjc] at hfp
    subst hij
    have ha : a ∈ MulAction.stabilizer G (inv (W ρ (D.orb.rep i))) := by
      rw [MulAction.mem_stabilizer_iff]
      exact hinv.symm
    exact compatible_of_equiv hsq (hi'.2.1 a ha).symm

end Hurwitz.ChainCertificate
