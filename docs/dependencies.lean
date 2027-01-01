
/-! Appended to `import QTS` by `docs/make_graphs.py`. Prints, for every definition and theorem of
QTS, its kind, the QTS results it uses directly, and the analysis facts it takes from Mathlib. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let root (n : Name) : Option Name := (env.getModuleIdxFor? n).map fun i =>
    env.header.moduleNames[i.toNat]!
  let ours (n : Name) : Bool := match root n with
    | some m => m.getRoot == `QTS
    | none => false
  -- the declaration a helper belongs to
  let rec owner (n : Name) : Name := match n with
    | .str p _ => if env.isProjectionFn n || n.isInternalDetail then owner p
        else match env.find? n with
          | some (.ctorInfo _) | some (.recInfo _) | none => owner p
          | _ => n
    | .num p _ => owner p
    | .anonymous => n
  let fact (n : Name) : Bool := match env.find? n, root n with
    | some (.thmInfo _), some m => !n.isInternalDetail &&
        ([`Mathlib.Analysis, `Mathlib.MeasureTheory, `Mathlib.Topology].any (·.isPrefixOf m))
    | _, _ => false
  let mut out : Std.HashMap Name (NameSet × NameSet) := {}
  for (n, c) in env.constants.toList do
    if ours n then
      let o := owner n
      let mut (q, f) := out.getD o ({}, {})
      let used := c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      for u in used do
        if ours u then
          if owner u != o then q := q.insert (owner u)
        else if fact u then f := f.insert u
      out := out.insert o (q, f)
  let mut lines := #[]
  for (n, (q, f)) in out.toList do
    let kind := match env.find? n with
      | some (.thmInfo _) => "theorem"
      | some (.inductInfo _) => "structure"
      | _ => "def"
    let join (s : NameSet) := " ".intercalate (s.toList.map toString)
    lines := lines.push s!"{kind}|{n}|{join q}|{join f}"
  IO.FS.writeFile "dependencies.txt" ("\n".intercalate lines.toList)
