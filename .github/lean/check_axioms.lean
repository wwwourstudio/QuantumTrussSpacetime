
/-! Appended by CI to `import QTS` and to a copy of `QTS.lean`. Fails if any declaration in the
project depends on an axiom other than Lean's standard three (`sorry` counts as one). -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ours (n : Name) : Bool := match env.getModuleIdxFor? n with
    | none => true
    | some i => env.header.moduleNames[i.toNat]!.getRoot == `QTS
  let consts := env.constants.fold (init := #[]) fun acc n c => if ours n then acc.push (n, c) else acc
  let mut theorems : Nat := 0
  for (n, c) in consts do
    if c matches .thmInfo _ then
      unless n.isInternalDetail do theorems := theorems + 1
    for a in ← collectAxioms n do
      unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        logError m!"{n} depends on the axiom {a}"
  if theorems < 400 then logError m!"only {theorems} theorems found; expected at least 400"
  logInfo m!"checked {theorems} theorems"
