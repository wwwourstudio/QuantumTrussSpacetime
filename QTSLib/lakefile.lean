import Lake
open Lake DSL

package qts where
  -- QTS does not use Lean's module system. Without this, Lake warns about it once per file and
  -- repeats each warning along the import chain, which doubles the log with every module.
  allowNonModules := true

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699"

@[default_target]
lean_lib QTS
