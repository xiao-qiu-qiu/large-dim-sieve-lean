import Audit
import LeanExport.Basic

namespace LargeSieve

example : ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ → ∀ B : ℝ, 0 ≤ B →
    Lower R₁ κ B (level κ C) (κ ^ (-(3/2 : ℝ))) := first_hit_lower

example : ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ → ∀ B : ℝ, 0 ≤ B →
    SieveLimit κ B (level κ C) (κ ^ (-(3/2 : ℝ))) := first_hit_liminf

example : ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ → ∀ B : ℝ, 0 ≤ B →
    Quantitative κ B (level κ C) := first_hit_quantitative

example : ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ k : ℕ, κ₀ ≤ (k : ℝ) →
    CoverBound k (level k (C+1)) := first_hit_cover

end LargeSieve

open Lean

/- Export only the checked types. The comparison normalizes expression
   indices, sharing and binder names. All four targets are monomorphic. -/
private def writeCheckedTypes (env : Environment) (targets : Array Name) (output : IO.FS.Stream) :
    IO Unit := IO.withStdout output <| LeanExport.M.run env do
  modify fun st => { st with visitedConstants := st.visitedConstants.insert ``Nat }
  for target in targets do
    let some info := env.find? target | throw (IO.userError s!"Unknown target {target}")
    let root ← LeanExport.dumpExpr info.type
    IO.println (Json.mkObj [("checked", toJson target.toString), ("type", toJson root),
      ("levelParams", Json.arr #[])]).compress

run_cmd do
  let some out := (← findOLean `Audit).parent | throwError "Missing build directory"
  let mut localNames : Std.HashSet String := {}
  for line in (← IO.FS.readFile (out / "modules.txt")).splitOn "\n" do
    unless line.isEmpty do
      localNames := localNames.insert line
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets := #[``LargeSieve.first_hit_lower, ``LargeSieve.first_hit_liminf,
    ``LargeSieve.first_hit_quantitative, ``LargeSieve.first_hit_cover]
  for target in targets do
    let info ← getConstInfo target
    unless (← findModuleOf? target) == some `Main && info.isTheorem && info.levelParams.isEmpty do
      throwError "Expected a monomorphic theorem in Main: {target}"
    let axioms ← collectAxioms target
    unless axioms.size == allowed.size && allowed.all (axioms.contains ·) do
      throwError "Unexpected dependencies of {target}: {axioms}"
    logInfo m!"Checked theorem {target}"
  let mut modules : Array String := #[]
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for mod in env.header.moduleNames, contents in env.header.moduleData do
    unless localNames.contains mod.toString do continue
    modules := modules.push mod.toString
    for info in contents.constants do
      if let .axiomInfo _ := info then throwError "Local postulate {info.name}"
      for ax in ← collectAxioms info.name do
        unless allowed.contains ax do throwError "{info.name} uses {ax}"
      declarations := declarations + 1
      if info.isTheorem then theorems := theorems + 1
  unless modules.contains "Main" && modules.contains "Audit" &&
      modules.contains "Conjectures.Goldbach.Landau1900Selberg1954KPrimeFactorsAsymptotic.Mertens" &&
      modules.size == localNames.size do
    throwError "Incomplete audit inventory"
  IO.FS.withFile (out / "audited-types.jsonl") .write fun handle =>
    writeCheckedTypes env targets (.ofHandle handle)
  logInfo m!"Audited modules {String.intercalate " " modules.toList}"
  logInfo m!"{modules.size} modules, {declarations} declarations, {theorems} theorems"
  logInfo "Axiom union [propext, Classical.choice, Quot.sound]"
  logInfo "WholeAudit passed"
