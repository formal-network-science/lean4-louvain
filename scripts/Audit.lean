module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Louvain/`
-- (`Basic/`, `External/` and the paper's library), the paper's Solution in `palomar/`, and every
-- module of the libraries this repository requires, but no Challenge, which holds a copy of the
-- paper's definitions under the library's names. Generate the lines of this repository with
--   { find Louvain -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic
import all NetSciCommunityDetection
import all Louvain.Aggregation
import all Louvain.Bridge
import all Louvain.Compute
import all Louvain.Defs
import all Louvain.Figure1
import all Louvain.FirstPhase
import all Louvain.Karate
import all Louvain.Karate.FirstPhase
import all Louvain.Karate.Network
import all Louvain.Karate.Weights
import all Louvain.Links
import all Louvain.Modularity
import all Louvain.Order
import all Louvain.Passes
import all Louvain.Ring.Counts
import all Louvain.Ring.FirstPass
import all Louvain.Ring.GlobalMax
import all Louvain.Ring.Output
import all Louvain.Ring.SecondPass
import all Louvain.SelfLoops
import all Louvain.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.


Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("Section 1, the range", ``Louvain.modularity_mem_Icc),
   ("Section 2, the first phase stops", ``Louvain.isLocalMax_of_sweeps),
   ("Section 2, the first phase has a result", ``Louvain.exists_firstPhase),
   ("Section 2, no individual move", ``Louvain.IsLocalMax.gain_nonpos),
   ("Section 2, no individual move, self-loops", ``Louvain.exists_firstPhase_gain_pos),
   ("Section 2, the order of the nodes", ``Louvain.output_depends_on_order),
   ("Eq. (2)", ``Louvain.equation2),
   ("Section 2, a move", ``Louvain.gain_eq_removal_add_insertion),
   ("Section 2, a removal", ``Louvain.removal_gain),
   ("Section 2, the second phase", ``Louvain.modularity_aggregate),
   ("Section 2, a pass", ``Louvain.Pass.cases),
   ("Section 2, communities of communities", ``Louvain.isIso_aggregate_aggregate),
   ("Section 2, the passes stop", ``Louvain.IsHierarchy.eventually_const),
   ("Section 2, an output", ``Louvain.exists_isOutput),
   ("Section 2, the maximum attained", ``Louvain.IsOutput.merge_le),
   ("Figure 1", ``Louvain.figure1),
   ("Section 2, the ring, first pass", ``Louvain.IsRingOfCliques.firstPass),
   ("Section 2, the ring, the maximum", ``Louvain.IsRingOfCliques.modularity_le),
   ("Section 2, the ring, the groups of 2", ``Louvain.IsRingOfCliques.modularity_eq_iff),
   ("Section 2, the ring, second pass", ``Louvain.IsRingOfCliques.secondPass),
   ("Section 2, the ring, another order", ``Louvain.IsRingOfCliques.exists_isOutput_lt),
   ("Section 2, the ring, final partition", ``Louvain.IsRingOfCliques.exists_isOutput_isPairing),
   ("Section 3, the Karate Club", ``Louvain.karate_passes),
   ("Section 4, the intermediate partitions", ``Louvain.Pass.isLocalMax)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Louvain/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``LouvainChallenge.modularity_mem_Icc,
   ``LouvainChallenge.equation2,
   ``LouvainChallenge.removal_gain,
   ``LouvainChallenge.gain_eq_removal_add_insertion,
   ``LouvainChallenge.firstPhase_stops,
   ``LouvainChallenge.exists_firstPhase,
   ``LouvainChallenge.firstPhase_gain_nonpos,
   ``LouvainChallenge.exists_firstPhase_gain_pos,
   ``LouvainChallenge.modularity_aggregate,
   ``LouvainChallenge.pass_cases,
   ``LouvainChallenge.hierarchy_stops,
   ``LouvainChallenge.exists_isOutput,
   ``LouvainChallenge.output_merge_le,
   ``LouvainChallenge.pass_isLocalMax,
   ``LouvainChallenge.output_depends_on_order,
   ``LouvainChallenge.figure1,
   ``LouvainChallenge.exists_ringOfCliques,
   ``LouvainChallenge.ring_firstPass,
   ``LouvainChallenge.ring_globalMax,
   ``LouvainChallenge.ring_secondPass,
   ``LouvainChallenge.ring_output,
   ``LouvainChallenge.ring_output_lt,
   ``LouvainChallenge.karate_passes]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Louvain` (`Basic/`, `External/`,
the paper's library and the Solution) but not the Challenge, or a module of a library this
repository requires. -/
meta def isLibraryModule (m : Name) : Bool :=
  ((`Louvain).isPrefixOf m && m != `Louvain.Challenge) || (`NetworkScience).isPrefixOf m ||
    (`NetSciCommunityDetection).isPrefixOf m

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
